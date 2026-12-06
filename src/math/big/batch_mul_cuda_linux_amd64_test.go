// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

import (
	"bytes"
	"fmt"
	"internal/testenv"
	"math/rand"
	"os"
	"slices"
	"strings"
	"testing"
)

// GGC_CUDA_MUL_CARRY=device makes the scalar route of this test binary
// resolve carries with the Carry kernel instead of on the host, to
// benchmark both (tests that depend on the choice set it themselves).
func init() {
	if os.Getenv("GGC_CUDA_MUL_CARRY") == "device" {
		cudaMulHostCarry = false
	}
}

// kernelMulCols and kernelCarry are the canonical kernels MulCols and
// Carry of _gen/kernels, renamed; TestCUDAMulCarryOracle checks that they
// are byte for byte the kernels the PTX is generated from.

func kernelMulCols(tx, ty uint32, z, x, y []uint32, nx, ny, jobs uint32) {
	nc := uint32(0)
	lo := uint32(0)
	hi := uint32(0)
	xb := uint32(0)
	yb := uint32(0)
	xi := uint32(0)
	yi := uint32(0)
	zi := uint32(0)
	xv := uint32(0)
	yv := uint32(0)
	w := uint32(0)
	p := uint64(0)
	q := uint64(0)
	a0 := uint64(0)
	a1 := uint64(0)
	nc = nx + ny
	nc = nc - 1
	if ty < jobs {
		if tx < nc {
			if tx >= ny {
				lo = tx - ny
				lo = lo + 1
			}
			hi = nx
			if tx < nx {
				hi = tx + 1
			}
			xb = ty * nx
			yb = ty * ny
			yb = yb + tx
			for i := lo; i < hi; i++ {
				xi = xb + i
				yi = yb - i
				xv = x[xi]
				yv = y[yi]
				p = uint64(xv)
				q = uint64(yv)
				p = p * q
				q = p & 4294967295
				a0 = a0 + q
				q = p >> 32
				a1 = a1 + q
			}
			zi = ty * nc
			zi = zi + tx
			zi = zi * 3
			w = uint32(a0)
			z[zi] = w
			q = a0 >> 32
			a1 = a1 + q
			w = uint32(a1)
			zi = zi + 1
			z[zi] = w
			a1 = a1 >> 32
			w = uint32(a1)
			zi = zi + 1
			z[zi] = w
		}
	}
}

func kernelCarry(tx, ty uint32, z, c []uint32, nx, ny, jobs uint32) {
	nz := uint32(0)
	nc := uint32(0)
	ci := uint32(0)
	zi := uint32(0)
	ze := uint32(0)
	w := uint32(0)
	s0 := uint64(0)
	s1 := uint64(0)
	s2 := uint64(0)
	t := uint64(0)
	cr := uint64(0)
	nz = nx + ny
	nc = nz - 1
	if ty == 0 {
		if tx < jobs {
			ci = tx * nc
			ci = ci * 3
			zi = tx * nz
			ze = zi + nc
			for i := zi; i < ze; i++ {
				w = c[ci]
				s0 = uint64(w)
				ci = ci + 1
				w = c[ci]
				s1 = uint64(w)
				ci = ci + 1
				w = c[ci]
				s2 = uint64(w)
				ci = ci + 1
				t = cr & 4294967295
				s0 = s0 + t
				w = uint32(s0)
				z[i] = w
				t = cr >> 32
				s1 = s1 + t
				t = s0 >> 32
				s1 = s1 + t
				s2 = s2 << 32
				cr = s1 + s2
			}
			w = uint32(cr)
			z[ze] = w
		}
	}
}

// checkKernelCopy fails t unless function name in this file is, byte for
// byte, function kernel of _gen/kernels/file renamed to name.
func checkKernelCopy(t *testing.T, file, kernel, name string) {
	t.Helper()
	src, err := os.ReadFile("_gen/kernels/" + file)
	if err != nil {
		t.Fatal(err)
	}
	self, err := os.ReadFile("batch_mul_cuda_linux_amd64_test.go")
	if err != nil {
		t.Fatal(err)
	}
	want, ok := bytes.CutPrefix(src, []byte("package kernels\n\n"))
	want = bytes.Replace(want, []byte("func "+kernel+"("), []byte("func "+name+"("), 1)
	i := bytes.Index(self, []byte("\nfunc "+name+"("))
	j := bytes.Index(self[i+1:], []byte("\n}\n"))
	if !ok || i < 0 || j < 0 || !bytes.Equal(self[i+1:i+1+j+3], want) {
		t.Fatalf("%s is not a copy of %s in _gen/kernels/%s", name, kernel, file)
	}
}

// emulateMul runs kernelMulCols on the CPU for one job (x and y may be
// the same slice) and returns its column sums.
func emulateMul(x, y []uint32) []uint32 {
	nx, ny := uint32(len(x)), uint32(len(y))
	c := make([]uint32, 3*(nx+ny-1))
	for tx := range nx + ny - 1 {
		kernelMulCols(tx, 0, c, x, y, nx, ny, 1)
	}
	return c
}

// limbsNat returns the nat with little-endian u32 limbs l.
func limbsNat(l []uint32) nat {
	z := make(nat, (len(l)+1)/2)
	copy(natLimbs(z), l)
	return z.norm()
}

// TestCUDAMulCarryOracle checks the host carry pass, which mirrors the
// Carry kernel outside its proof, against the kernel's Go oracle: on the
// column sums of real products and on arbitrary column words. It needs
// no device.
func TestCUDAMulCarryOracle(t *testing.T) {
	checkKernelCopy(t, "mulcols.go", "MulCols", "kernelMulCols")
	checkKernelCopy(t, "carry.go", "Carry", "kernelCarry")
	r := rand.New(rand.NewSource(1))
	check := func(name string, c []uint32, nx, ny int, want nat) {
		t.Helper()
		nc := len(c) / 3
		kz := make([]uint32, nc+1)
		kernelCarry(0, 0, kz, c, uint32(nx), uint32(ny), 1)
		hz := make([]uint32, nc+1)
		ok := mulCarryHost(hz, c)
		if !slices.Equal(hz, kz) {
			t.Fatalf("%s: host carry differs from the Carry kernel", name)
		}
		if want != nil && (!ok || limbsNat(hz).cmp(want) != 0) {
			t.Fatalf("%s: host carry = %v, ok = %v; want the product", name, limbsNat(hz), ok)
		}
	}
	for _, s := range [][2]int{{1, 1}, {1, 2}, {2, 1}, {3, 5}, {7, 1}, {1, 7}, {64, 64}, {129, 3}, {300, 301}, {1000, 1000}} {
		for kind := range 3 {
			x, y := make([]uint32, s[0]), make([]uint32, s[1])
			for _, l := range [][]uint32{x, y} {
				for i := range l {
					switch kind {
					case 0:
						l[i] = r.Uint32()
					case 1:
						l[i] = 1<<32 - 1 // longest carries
					case 2:
						l[i] = uint32(i % 2)
					}
				}
				l[len(l)-1] |= 1 << 31
			}
			want := nat(nil).mulCPU(nil, limbsNat(x), limbsNat(y))
			check(fmt.Sprintf("%v kind %d", s, kind), emulateMul(x, y), s[0], s[1], want)
			if s[0] == s[1] {
				check(fmt.Sprintf("%v kind %d square", s, kind), emulateMul(x, x), s[0], s[0], nat(nil).sqrCPU(nil, limbsNat(x)))
			}
		}
	}
	// Column words that no product gives: the largest sums the Carry
	// contract allows, and arbitrary words (the mirror must agree
	// operation for operation, even outside the contract).
	for _, nc := range []int{1, 2, 17, 1000} {
		for kind := range 2 {
			c := make([]uint32, 3*nc)
			for i := range nc {
				if kind == 0 {
					// The contract's bound m·(2^32-1)^2 with m = nc.
					v := nat(nil).mulAddWW(nat{(1<<32 - 1) * (1<<32 - 1)}, Word(nc), 0)
					copy(c[3*i:3*i+3], natLimbs(v))
				} else {
					c[3*i], c[3*i+1], c[3*i+2] = r.Uint32(), r.Uint32(), r.Uint32()
				}
			}
			check(fmt.Sprintf("nc %d kind %d", nc, kind), c, nc, 1, nil)
		}
	}
}

// TestCUDAMulChunk checks the launch bounds derived from the kernels'
// u32 index expressions.
func TestCUDAMulChunk(t *testing.T) {
	const u32 = 1<<32 - 1
	for _, s := range [][3]int{
		{1, 1, 65535}, {8, 8, 65535}, {64, 64, 65535},
		{1 << 19, 1<<19 + 1, u32 / (3 << 20)},
		{u32/3 - 1000, 1001, 1}, {u32/3 - 1000, 1002, 0}, // nc = (2^32-1)/3 is the largest single job
		{1 << 31, 1 << 31, 0}, {u32, 1, 0}, {0, 5, 0}, {5, 0, 0},
	} {
		nx, ny, want := s[0], s[1], s[2]
		got := mulChunk(nx, ny)
		if got != want {
			t.Errorf("mulChunk(%d, %d) = %d; want %d", nx, ny, got, want)
			continue
		}
		if got == 0 {
			continue
		}
		// Every u32 the kernels compute for a launch of got jobs.
		J, nc, nz := uint64(got), uint64(nx+ny-1), uint64(nx+ny)
		for _, v := range []uint64{nz, J*uint64(nx) - 1, (J-1)*uint64(ny) + nc - 1, 3*J*nc - 1, 3 * J * nc, J*nz - 1} {
			if v > u32 {
				t.Errorf("mulChunk(%d, %d) = %d: an index reaches %d", nx, ny, got, v)
			}
		}
		if got < 65535 && 3*(J+1)*nc <= u32 {
			t.Errorf("mulChunk(%d, %d) = %d is not the largest chunk", nx, ny, got)
		}
	}
	defer func(c int) { cudaMulBatchChunk = c }(cudaMulBatchChunk)
	cudaMulBatchChunk = 3
	if got := mulChunk(8, 8); got != 3 {
		t.Errorf("mulChunk(8, 8) with cudaMulBatchChunk = 3: %d", got)
	}
	for _, n := range []int{1, 31, 32, 33, 255, 256, 257, 1 << 25} {
		g, b := cudaLinearGrid(n)
		if b[0]%32 != 0 || b[0] > 1024 || uint64(g[0])*uint64(b[0]) < uint64(n) || uint64(g[0])*uint64(b[0]) >= uint64(n)+uint64(b[0]) || g[1] != 1 || b[1] != 1 {
			t.Errorf("cudaLinearGrid(%d) = %v, %v", n, g, b)
		}
	}
}

// mulTestNat returns an n-word operand: random (kind 0), all ones (1),
// random with top Word 1, an odd number of u32 limbs (2), or random with
// zero top Words (3, not normalized).
func mulTestNat(r *rand.Rand, n, kind int) nat {
	switch kind {
	case 1:
		return batchNat(r, n, 1)
	case 2:
		x := batchNat(r, n, 0)
		x[n-1] = 1
		return x
	case 3:
		x := batchNat(r, n, 0)
		x[n-1], x[n-2] = 0, 0
		return x
	}
	return batchNat(r, n, 0)
}

// withCarryModes runs f with host and with device carries.
func withCarryModes(t *testing.T, f func(t *testing.T)) {
	defer func(h bool) { cudaMulHostCarry = h }(cudaMulHostCarry)
	for _, host := range []bool{true, false} {
		cudaMulHostCarry = host
		t.Run(fmt.Sprintf("hostcarry=%v", host), f)
	}
}

// TestCUDAIntMul requires every eligible Int.Mul and nat.mul of distinct
// operands to publish a nat.mul device product.
func TestCUDAIntMul(t *testing.T) {
	requireCUDA(t)
	n := cudaMulMinWords
	r := rand.New(rand.NewSource(2))
	cases := []struct {
		name string
		x, y nat
	}{
		{"allones", mulTestNat(r, n, 1), mulTestNat(r, n, 1)}, // long carries
		{"balanced", mulTestNat(r, n+1, 0), mulTestNat(r, n+3, 0)},
		{"oddlimbs", mulTestNat(r, n, 2), mulTestNat(r, n+5, 2)},
		{"unbalanced", mulTestNat(r, n+501, 0), mulTestNat(r, 37, 1)},
		{"by1word", mulTestNat(r, n, 1), nat{_M}},
		{"1wordby", nat{3}, mulTestNat(r, n+1, 2)},
	}
	// Each case makes eligible Int.Mul calls with z new, x or y (x is
	// negative), and one nat.mul of an unnormalized x (zero top Words)
	// whose storage z reuses. The simulator interprets PTX, so the cases
	// with two long operands make only one call each.
	var calls uint64
	for _, c := range cases {
		if min(len(c.x), len(c.y)) < 64 {
			calls += 4
		} else {
			calls++
		}
	}
	withCarryModes(t, func(t *testing.T) {
		requirePublished(t, cudaSqrRoute, 0, func() {
			requirePublished(t, cudaMulRoute, calls, func() {
				for i, c := range cases {
					want := nat(nil).mulCPU(nil, nat(nil).set(c.x), nat(nil).set(c.y))
					cheap := min(len(c.x), len(c.y)) < 64
					for alias := range 3 {
						if !cheap && alias != i%3 {
							continue
						}
						x := &Int{abs: nat(nil).set(c.x), neg: true}
						y := &Int{abs: nat(nil).set(c.y)}
						z := new(Int)
						switch alias {
						case 1:
							z = x
						case 2:
							z = y
						}
						if z.Mul(x, y); !z.neg || z.abs.cmp(want) != 0 || !normalized(z) {
							t.Fatalf("%s alias %d: Int.Mul wrong", c.name, alias)
						}
						if x != z && x.abs.cmp(c.x) != 0 || y != z && y.abs.cmp(c.y) != 0 {
							t.Fatalf("%s alias %d: Int.Mul changed an unaliased input", c.name, alias)
						}
					}
					if cheap {
						x := append(nat(nil).set(c.x), 0, 0)
						if got := x[:0].mul(nil, x, c.y); got.cmp(want) != 0 || len(got) > 0 && got[len(got)-1] == 0 {
							t.Fatalf("%s: unnormalized nat.mul wrong", c.name)
						}
					}
				}
			})
		})
	})
}

// TestCUDAIntSqr requires every eligible z.Mul(x, x), which pointer
// identity sends to nat.sqr, to publish a nat.sqr device square.
func TestCUDAIntSqr(t *testing.T) {
	requireCUDA(t)
	n := cudaMulMinWords
	r := rand.New(rand.NewSource(3))
	xs := []nat{mulTestNat(r, n, 1), mulTestNat(r, n+1, 2)}
	withCarryModes(t, func(t *testing.T) {
		// Per value: z.Mul(x, x), then x.Mul(x, x) or nat.sqr.
		requirePublished(t, cudaMulRoute, 0, func() {
			requirePublished(t, cudaSqrRoute, uint64(2*len(xs)), func() {
				for i, v := range xs {
					want := nat(nil).mulCPU(nil, nat(nil).set(v), nat(nil).set(v))
					x := &Int{abs: nat(nil).set(v), neg: true}
					if z := new(Int).Mul(x, x); z.neg || z.abs.cmp(want) != 0 || x.abs.cmp(v) != 0 {
						t.Fatalf("%d: Int.Mul(x, x) wrong", i)
					}
					if i == 0 {
						if x.Mul(x, x); x.neg || x.abs.cmp(want) != 0 {
							t.Fatalf("%d: x.Mul(x, x) wrong", i)
						}
					} else if got := nat(nil).sqr(nil, v); got.cmp(want) != 0 {
						t.Fatalf("%d: nat.sqr wrong", i)
					}
				}
			})
		})
		// Equal values that are not the same Int multiply as nat.mul.
		x := &Int{abs: xs[0]}
		requirePublished(t, cudaMulRoute, 1, func() { new(Int).Mul(x, new(Int).Set(x)) })
	})
}

// TestCUDAMulEligibility checks the size bounds of the scalar route.
func TestCUDAMulEligibility(t *testing.T) {
	requireCUDA(t)
	n := cudaMulMinWords
	r := rand.New(rand.NewSource(4))
	defer func(m int) { cudaMulMaxWords = m }(cudaMulMaxWords)
	cudaMulMaxWords = n + 10
	for _, c := range []struct {
		m, n int
		want uint64
	}{
		{n - 1, n - 1, 0}, {n - 1, 2, 0}, {n, 1, 1}, {1, n, 1}, {n - 1, n, 0}, // n-1 + n > max
		{n, 10, 1}, {n, 11, 0}, {n + 9, 1, 1}, {n + 10, 1, 0}, {n, 0, 0},
	} {
		x, y := mulTestNat(r, c.m, 0), mulTestNat(r, c.n, 1)
		if c.n == 0 {
			y = nil
		}
		want := nat(nil).mulCPU(nil, nat(nil).set(x), nat(nil).set(y))
		requirePublished(t, cudaMulRoute, c.want, func() {
			if got := nat(nil).mul(nil, x, y); got.cmp(want) != 0 {
				t.Errorf("%dx%d Words: mul wrong", c.m, c.n)
			}
		})
	}
}

// mulBatchTestItems returns a mixed batch: zero and signed operands of
// several sizes, squares by pointer identity, and items whose operands
// are swapped versions of one shape.
func mulBatchTestItems(r *rand.Rand, n int) (x, y []*Int) {
	vals := batchTestValues(r)
	for i := range n {
		a, b := vals[r.Intn(len(vals))], vals[r.Intn(len(vals))]
		switch i % 7 {
		case 0:
			b = a
		case 3:
			a, b = vals[len(vals)-1], vals[len(vals)-4]
		case 4:
			a, b = vals[len(vals)-4], vals[len(vals)-1]
		}
		x, y = append(x, a), append(y, b)
	}
	return x, y
}

// deviceItems returns how many items of a batch have only nonzero
// operands, and their total length in Words.
func deviceItems(ops ...[]*Int) (n uint64, words uint64) {
	for i := range ops[0] {
		var w uint64
		zero := false
		for _, s := range ops {
			w += uint64(len(s[i].abs))
			zero = zero || len(s[i].abs) == 0
		}
		if !zero {
			n++
			words += w
		}
	}
	return n, words
}

// checkXfer fails t unless f made the mul routes upload in bytes and
// download out bytes.
func checkXfer(t *testing.T, in, out uint64, f func()) {
	t.Helper()
	i0, o0 := cudaMulXfer.in.Load(), cudaMulXfer.out.Load()
	f()
	if i, o := cudaMulXfer.in.Load()-i0, cudaMulXfer.out.Load()-o0; i != in || o != out {
		t.Fatalf("transferred %d bytes in and %d out; want %d and %d", i, o, in, out)
	}
}

// TestCUDAMulBatch requires mulBatch to publish one device product per
// item with nonzero operands, and checks the batch against Int.Mul.
func TestCUDAMulBatch(t *testing.T) {
	requireCUDA(t)
	r := rand.New(rand.NewSource(5))
	run := func(name string, z, x, y []*Int) {
		t.Helper()
		cx, cy := cloneInts(x), cloneInts(y)
		want := make([]*Int, len(x))
		for i := range want {
			want[i] = new(Int).Mul(cx[i], cy[i])
		}
		n, words := deviceItems(x, y)
		requirePublished(t, cudaMulBatchRoute, n, func() {
			checkXfer(t, 8*words, 8*words, func() { mulBatch(z, x, y) })
		})
		checkInts(t, name, z, want)
	}
	x, y := mulBatchTestItems(r, 300)
	cx, cy := cloneInts(x), cloneInts(y)
	run("mixed", sentinels(len(x)), x, y)
	checkInts(t, "mixed inputs", x, cx)
	checkInts(t, "mixed inputs", y, cy)
	run("0 jobs", nil, nil, nil)
	one := []*Int{{abs: batchNat(r, 5, 1), neg: true}}
	run("1 job", sentinels(1), one, one)
	// Outputs that are inputs of the same and of later items.
	x, y = mulBatchTestItems(r, 40)
	z := sentinels(len(x))
	z[1], z[2], z[3], z[4] = x[1], y[2], x[30], y[31]
	run("aliased", z, x, y)

	// Chunks: groups of 1 to 7 jobs, at most 3 per launch.
	defer func(c int) { cudaMulBatchChunk = c }(cudaMulBatchChunk)
	cudaMulBatchChunk = 3
	for n := 1; n <= 7; n++ {
		x := benchInts(n, func(int) *Int { return &Int{abs: batchNat(r, 4, 1), neg: true} })
		y := benchInts(n, func(i int) *Int { return &Int{abs: batchNat(r, 1+i%2*3, 0)} })
		run(fmt.Sprintf("chunk %d", n), sentinels(n), x, y)
	}
	x, y = mulBatchTestItems(r, 100)
	run("chunked mixed", sentinels(len(x)), x, y)
}

// TestCUDAMulPairsBatch requires mulPairsBatch to publish one device
// product per item with nonzero operands, and that it downloads only the
// outer products: the inner ones stay on the device.
func TestCUDAMulPairsBatch(t *testing.T) {
	requireCUDA(t)
	r := rand.New(rand.NewSource(6))
	run := func(name string, z, a, b, c, d []*Int) {
		t.Helper()
		ca, cb, cc, cd := cloneInts(a), cloneInts(b), cloneInts(c), cloneInts(d)
		want := make([]*Int, len(a))
		for i := range want {
			want[i] = new(Int).Mul(new(Int).Mul(ca[i], cb[i]), new(Int).Mul(cc[i], cd[i]))
		}
		n, words := deviceItems(a, b, c, d)
		requirePublished(t, cudaMulPairsRoute, n, func() {
			// Inputs up, outer products (as long as the inputs) down.
			checkXfer(t, 8*words, 8*words, func() { mulPairsBatch(z, a, b, c, d) })
		})
		checkInts(t, name, z, want)
	}
	a, b := mulBatchTestItems(r, 200)
	c, d := mulBatchTestItems(r, 200)
	ca, cb := cloneInts(a), cloneInts(b)
	run("mixed", sentinels(len(a)), a, b, c, d)
	checkInts(t, "mixed inputs", a, ca)
	checkInts(t, "mixed inputs", b, cb)
	run("0 jobs", nil, nil, nil, nil, nil)
	one := []*Int{{abs: batchNat(r, 5, 1), neg: true}}
	run("1 job", sentinels(1), one, one, []*Int{NewInt(-3)}, one)
	z := sentinels(len(a))
	z[1], z[2], z[3] = a[1], d[1], c[50]
	run("aliased", z, a, b, c, d)

	defer func(c int) { cudaMulBatchChunk = c }(cudaMulBatchChunk)
	cudaMulBatchChunk = 2
	for n := 1; n <= 5; n++ {
		s := make([][]*Int, 4)
		for k := range s {
			s[k] = benchInts(n, func(i int) *Int { return &Int{abs: batchNat(r, 1+k+i%2, 0), neg: i%3 == k} })
		}
		run(fmt.Sprintf("chunk %d", n), sentinels(n), s[0], s[1], s[2], s[3])
	}
	a, b = mulBatchTestItems(r, 60)
	run("chunked mixed", sentinels(len(a)), a, b, c[:60], d[:60])
}

// TestCUDAMulIneligible checks that work outside the routes' domains is
// computed correctly on the CPU and publishes nothing. It needs no device.
func TestCUDAMulIneligible(t *testing.T) {
	r := rand.New(rand.NewSource(7))
	n := cudaMulMinWords
	defer func(e, b bool, m, w int) {
		cudaMulEnabled, cudaBatchEnabled, cudaMulMaxWords, cudaMulBatchMaxWords = e, b, m, w
	}(cudaMulEnabled, cudaBatchEnabled, cudaMulMaxWords, cudaMulBatchMaxWords)
	x, y := mulTestNat(r, n, 0), mulTestNat(r, 3, 1)
	want := nat(nil).mulCPU(nil, nat(nil).set(x), nat(nil).set(y))
	small := mulTestNat(r, n-1, 1)
	wantSmall := nat(nil).sqrCPU(nil, nat(nil).set(small))
	bx, by := mulBatchTestItems(r, 50)
	wantBatch := make([]*Int, len(bx))
	wantPairs := make([]*Int, len(bx))
	for i := range bx {
		wantBatch[i] = new(Int).Mul(bx[i], by[i])
		wantPairs[i] = new(Int).Mul(wantBatch[i], wantBatch[i])
	}
	zero := benchInts(5, func(int) *Int { return new(Int) })
	check := func(name string) {
		t.Helper()
		requirePublished(t, cudaMulRoute, 0, func() {
			if got := nat(nil).mul(nil, x, y); got.cmp(want) != 0 {
				t.Errorf("%s: mul wrong", name)
			}
		})
		requirePublished(t, cudaSqrRoute, 0, func() {
			if got := nat(nil).sqr(nil, small); got.cmp(wantSmall) != 0 {
				t.Errorf("%s: sqr below cudaMulMinWords wrong", name)
			}
		})
		requirePublished(t, cudaMulBatchRoute, 0, func() {
			z := sentinels(len(bx))
			mulBatch(z, bx, by)
			checkInts(t, name+": mulBatch", z, wantBatch)
			z = sentinels(len(zero))
			mulBatch(z, zero, bx[:len(zero)])
			checkInts(t, name+": mulBatch of zeros", z, zero)
		})
		requirePublished(t, cudaMulPairsRoute, 0, func() {
			z := sentinels(len(bx))
			mulPairsBatch(z, bx, by, bx, by)
			checkInts(t, name+": mulPairsBatch", z, wantPairs)
		})
	}
	cudaMulEnabled, cudaBatchEnabled = false, false
	check("routes disabled")
	cudaMulEnabled, cudaBatchEnabled = true, true
	cudaMulMaxWords = n + 2       // x*y has n+3 Words
	cudaMulBatchMaxWords = 1 << 8 // smaller than any of the batches
	check("over the size limits")
}

// TestCUDAMulUnavailable checks the CPU fallback of every mul route when
// no CUDA device is visible.
func TestCUDAMulUnavailable(t *testing.T) {
	cudaMulFallbackChild(t, "GGC_TEST_CUDA_MUL_UNAVAILABLE", "CUDA_VISIBLE_DEVICES=")
}

// TestCUDAMulDeviceFault checks the CPU fallback of every mul route when
// every kernel faults: the simulated driver stops each thread after a few
// instructions. Hardware has no such knob.
func TestCUDAMulDeviceFault(t *testing.T) {
	requireCUDA(t)
	if os.Getenv("GGC_CUDA_SIMULATOR") != "1" {
		t.Skip("needs the simulated driver (GGC_CUDA_SIMULATOR=1)")
	}
	cudaMulFallbackChild(t, "GGC_TEST_CUDA_MUL_FAULT", "CUDASIM_MAX_STEPS=20")
}

// cudaMulFallbackChild reruns the calling test in a child process with
// env (and cold sessions), where checkCUDAMulFallback must pass.
func cudaMulFallbackChild(t *testing.T, child, env string) {
	if os.Getenv(child) != "1" {
		exe, err := os.Executable()
		if err != nil {
			t.Fatal(err)
		}
		cmd := testenv.Command(t, exe, "-test.run=^"+t.Name()+"$", "-test.v")
		cmd.Env = append(cmd.Environ(), child+"=1", env, "GGC_CUDA_WARM=")
		out, err := cmd.CombinedOutput()
		if err != nil || !strings.Contains(string(out), "--- PASS: "+t.Name()) {
			t.Fatalf("child with %s: %v\n%s", env, err, out)
		}
		return
	}
	checkCUDAMulFallback(t)
}

func checkCUDAMulFallback(t *testing.T) {
	if !cudaMulEnabled || !cudaBatchEnabled {
		t.Fatal("the mul routes are disabled (GGC_CUDA_ROUTES=0?)")
	}
	r := rand.New(rand.NewSource(8))
	n := cudaMulMinWords
	cx, cy := mulTestNat(r, n, 1), mulTestNat(r, 5, 0)
	want := nat(nil).mulCPU(nil, cx, cy)
	wantSq := nat(nil).sqrCPU(nil, cx)
	requirePublished(t, cudaMulRoute, 0, func() {
		x, y := &Int{abs: nat(nil).set(cx)}, &Int{abs: nat(nil).set(cy), neg: true}
		if z := new(Int).Mul(x, y); !z.neg || z.abs.cmp(want) != 0 || x.abs.cmp(cx) != 0 || y.abs.cmp(cy) != 0 {
			t.Fatal("fallback Int.Mul wrong, or inputs changed")
		}
		if x.Mul(x, y); !x.neg || x.abs.cmp(want) != 0 || y.abs.cmp(cy) != 0 {
			t.Fatal("fallback x.Mul(x, y) wrong")
		}
	})
	requirePublished(t, cudaSqrRoute, 0, func() {
		x := &Int{abs: nat(nil).set(cx)}
		if x.Mul(x, x); x.abs.cmp(wantSq) != 0 {
			t.Fatal("fallback x.Mul(x, x) wrong")
		}
	})
	x, y := mulBatchTestItems(r, 60)
	bx, by := cloneInts(x), cloneInts(y)
	wantBatch := make([]*Int, len(x))
	wantPairs := make([]*Int, len(x))
	for i := range x {
		wantBatch[i] = new(Int).Mul(bx[i], by[i])
		wantPairs[i] = new(Int).Mul(wantBatch[i], wantBatch[i])
	}
	requirePublished(t, cudaMulBatchRoute, 0, func() {
		z := sentinels(len(x))
		mulBatch(z, x, y)
		checkInts(t, "fallback mulBatch", z, wantBatch)
	})
	checkInts(t, "fallback mulBatch inputs", x, bx)
	checkInts(t, "fallback mulBatch inputs", y, by)
	requirePublished(t, cudaMulPairsRoute, 0, func() {
		z := sentinels(len(x))
		z[0] = x[0] // an output that is an input
		mulPairsBatch(z, x, y, bx, by)
		checkInts(t, "fallback mulPairsBatch", z, wantPairs)
	})
}
