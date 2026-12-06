// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernels

// MulCols(tx, ty uint32, z, x, y []uint32, nx, ny, jobs uint32)
//
// Exact column sums of jobs independent products x_j·y_j, x_j of nx limbs
// and y_j of ny limbs, nc = nx+ny-1 columns per job.
//
//	x  in   jobs*nx     x_j = x[j*nx : (j+1)*nx]
//	y  in   jobs*ny     y_j = y[j*ny : (j+1)*ny]
//	z  out  3*jobs*nc   column c of job j: z[3*(j*nc+c) : 3*(j*nc+c)+3]
//
// Launch: column tx, job ty; any grid with gx*bx >= nc and gy >= jobs.
// Thread (c, j), c < nc, j < jobs, stores the 96-bit little-endian sum
// S_c = Σ x_j[i]·y_j[c-i] over lo <= i <= hi, lo = max(0, c-ny+1),
// hi = min(c, nx-1). It has at most min(nx, ny) < 2^32 terms, so
// S_c <= min(nx, ny)·(2^32-1)^2 < 2^96; the thread sums the low and high
// halves of the 64-bit products separately, each sum < 2^64.
// Preconditions: nx, ny >= 1; buffer lengths at least as above, all
// < 2^32. x and y may be the same buffer (squares: y = x, nx = ny), since
// both are only read; z overlaps neither.
// Footprint of thread (c, j): reads x[j*nx+lo .. j*nx+hi] and
// y[j*ny+c-hi .. j*ny+c-lo]; writes its three z cells. Other threads
// access nothing.
//
// Carry(tx, ty uint32, z, c []uint32, nx, ny, jobs uint32)
//
// Resolves the column sums of MulCols into products of nx+ny limbs.
//
//	c  in   3*jobs*nc       MulCols output
//	z  out  jobs*(nx+ny)    x_j·y_j = z[j*(nx+ny) : (j+1)*(nx+ny)]
//
// Launch: job tx; ty must be 0; any grid with gx*bx >= jobs (threads with
// ty > 0 do nothing). Thread j runs, with cr = 0, for c = 0, …, nc-1:
// v = S_c + cr, z[j*(nx+ny)+c] = v mod 2^32, cr = v >> 32; then stores
// the final cr in z[j*(nx+ny)+nc].
// Carry bound: with m = min(nx, ny), S_c <= m·(2^32-1)^2, and by induction
// cr < m·2^32 <= 2^64 after every column, since
// (m·(2^32-1)^2 + m·2^32 - 1) >> 32 < m·2^32. So cr fits in a uint64,
// and S_c + cr is formed exactly from the three column words. The final
// cr is the top limb of a product of nx+ny limbs, so it is < 2^32.
// TestMulColsCarry asserts both bounds for every job it runs.
// Preconditions: as MulCols, and c holds sums with S_c <= m·(2^32-1)^2
// (any MulCols result does). Other inputs stay in bounds but give
// meaningless limbs.
// Footprint of thread j: reads c[3*j*nc : 3*(j+1)*nc]; writes
// z[j*(nx+ny) : (j+1)*(nx+ny)].

import (
	"math/big"
	"math/rand/v2"
	"testing"
)

const sentinel = 0xdeadbeef

func fill(n int, v uint32) []uint32 {
	s := make([]uint32, n)
	for i := range s {
		s[i] = v
	}
	return s
}

// mulPatterns returns operands of n limbs: zero, one, all ones, the top
// bit, alternating limbs, a long carry chain, and random values.
func mulPatterns(r *rand.Rand, n int) []*big.Int {
	alt := new(big.Int)
	for i := range n {
		alt.Lsh(alt, 32)
		if i%2 == 0 {
			alt.Or(alt, big.NewInt(1<<32-1))
		}
	}
	chain := new(big.Int).Lsh(allOnes(32*n-1), 1) // all ones but bit 0
	return []*big.Int{
		new(big.Int), big.NewInt(1), allOnes(32 * n), new(big.Int).Lsh(big.NewInt(1), uint(32*n-1)),
		alt, chain, randBits(r, 32*n), randBits(r, 32*n),
	}
}

// checkMul runs MulCols and Carry for the jobs x_j·y_j and compares every
// column sum and every product limb with math/big. With square set, y is
// x and both kernels' x and y are the same buffer.
func checkMul(t *testing.T, nx, ny int, xs, ys []*big.Int, square bool) {
	t.Helper()
	jobs := len(xs)
	nc := nx + ny - 1
	var x, y []uint32
	for j := range jobs {
		x = append(x, limbs(t, xs[j], nx)...)
		if !square {
			y = append(y, limbs(t, ys[j], ny)...)
		}
	}
	if square {
		ys = xs
	}

	// MulCols.
	ux, uy, uj, unc := uint32(nx), uint32(ny), uint32(jobs), uint32(nc)
	gx, gy := roundUp(nc), uj+1
	work := func(tx, ty uint32) bool { return tx < unc && ty < uj }
	bufs := [][]uint32{fill(3*jobs*nc, sentinel), x, y}
	body := func(b [][]uint32, tx, ty uint32) { MulCols(tx, ty, b[0], b[1], b[2], ux, uy, uj) }
	if square {
		bufs = bufs[:2]
		body = func(b [][]uint32, tx, ty uint32) { MulCols(tx, ty, b[0], b[1], b[1], ux, uy, uj) }
	}
	res := launch(t, gx, gy, bufs, work, body)
	if !equalBufs(res[1:], bufs[1:]) {
		t.Fatalf("MulCols changed an operand")
	}
	cols := res[0]
	if nx*ny*jobs <= 4096 {
		fbufs, want := bufs, res
		if square {
			fbufs, want = [][]uint32{bufs[0], x, x}, [][]uint32{res[0], x, x}
		}
		checkFootprint(t, "MulCols", gx, gy, fbufs, []uint32{ux, uy, uj}, work, func(tx, ty uint32) (rd, wr [][]uint32) {
			lo, hi := uint32(0), min(tx, ux-1)
			if tx >= uy {
				lo = tx - uy + 1
			}
			return [][]uint32{nil, span(ty*ux+lo, hi-lo+1), span(ty*uy+tx-hi, hi-lo+1)},
				[][]uint32{span(3*(ty*unc+tx), 3), nil, nil}
		}, want)
	}
	bound := new(big.Int).Lsh(big.NewInt(int64(min(nx, ny))), 32)
	for j := range jobs {
		xj, yj := limbs(t, xs[j], nx), limbs(t, ys[j], ny)
		cr := new(big.Int)
		for c := range nc {
			want := new(big.Int)
			for i := max(0, c-ny+1); i <= min(c, nx-1); i++ {
				want.Add(want, new(big.Int).Mul(big.NewInt(int64(xj[i])), big.NewInt(int64(yj[c-i]))))
			}
			k := 3 * (j*nc + c)
			if got := value(cols[k : k+3]); got.Cmp(want) != 0 {
				t.Fatalf("MulCols %dx%d job %d column %d: got %#x, want %#x", nx, ny, j, c, got, want)
			}
			cr.Add(cr, want).Rsh(cr, 32)
			if cr.Cmp(bound) >= 0 {
				t.Fatalf("Carry %dx%d job %d column %d: carry %#x exceeds min(nx, ny)·2^32", nx, ny, j, c, cr)
			}
		}
		if cr.BitLen() > 32 {
			t.Fatalf("Carry %dx%d job %d: final carry %#x exceeds 32 bits", nx, ny, j, cr)
		}
	}

	// Carry.
	nz := nx + ny
	gx = roundUp(jobs)
	work = func(tx, ty uint32) bool { return tx < uj && ty == 0 }
	bufs = [][]uint32{fill(jobs*nz, sentinel), cols}
	res = launch(t, gx, 2, bufs, work, func(b [][]uint32, tx, ty uint32) { Carry(tx, ty, b[0], b[1], ux, uy, uj) })
	if !equalBufs(res[1:], bufs[1:]) {
		t.Fatalf("Carry changed its input")
	}
	if nc*jobs <= 4096 {
		checkFootprint(t, "Carry", gx, 2, bufs, []uint32{ux, uy, uj}, work, func(tx, ty uint32) (rd, wr [][]uint32) {
			return [][]uint32{nil, span(3*tx*unc, 3*unc)}, [][]uint32{span(tx*uint32(nz), uint32(nz)), nil}
		}, res)
	}
	for j := range jobs {
		want := new(big.Int).Mul(xs[j], ys[j])
		if got := value(res[0][j*nz : (j+1)*nz]); got.Cmp(want) != 0 {
			t.Fatalf("%dx%d job %d: %#x·%#x: got %#x, want %#x", nx, ny, j, xs[j], ys[j], got, want)
		}
	}
}

func TestMulColsCarry(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	for _, sz := range [][2]int{
		{1, 1}, {1, 2}, {2, 1}, {1, 7}, {7, 1}, {3, 5}, {5, 3}, {7, 7}, {8, 8},
		{16, 16}, {33, 17}, {17, 33}, {64, 64}, {100, 1}, {1, 100}, {128, 3},
	} {
		nx, ny := sz[0], sz[1]
		px, py := mulPatterns(r, nx), mulPatterns(r, ny)
		var xs, ys []*big.Int
		for i := range px {
			for j := range py {
				if i == j || i == len(px)-1 || j == 2 {
					xs, ys = append(xs, px[i]), append(ys, py[j])
				}
			}
		}
		checkMul(t, nx, ny, xs, ys, false)
		if nx == ny {
			checkMul(t, nx, nx, px, nil, true)
		}
	}

	// One large job each: a square of all ones (longest carries), a
	// random square, a huge-by-one-word product and an unbalanced one.
	checkMul(t, 512, 512, []*big.Int{allOnes(512 * 32)}, nil, true)
	checkMul(t, 384, 384, []*big.Int{randBits(r, 384*32)}, nil, true)
	checkMul(t, 1024, 1, []*big.Int{allOnes(1024 * 32), randBits(r, 1024*32)}, []*big.Int{allOnes(32), randBits(r, 32)}, false)
	checkMul(t, 1, 1024, []*big.Int{allOnes(32)}, []*big.Int{allOnes(1024 * 32)}, false)
	checkMul(t, 2000, 7, []*big.Int{randBits(r, 2000*32)}, []*big.Int{randBits(r, 7*32)}, false)
}
