// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernels

// MontPow(tx, ty uint32, z, c, s []uint32, n, e, jobs, stride uint32)
//
// Whole modular exponentiations x_j^y_j mod m_j, one per thread, with the
// arithmetic contract of MontExp (odd moduli m_j < R = 2^(32n), n >= 1
// limbs, exponents of e >= 1 limbs) and another layout and method.
//
// Layout: every buffer is interleaved by job. A buffer of k words per job
// has k rows of stride cells, stride >= jobs: word w of job j is cell
// w*stride + j, so threads j, j+1, ... access consecutive cells. It has
// at least (k-1)*stride + jobs cells. The cells w*stride + t with
// jobs <= t < stride are never accessed.
//
//	c  in       rl = 3n+e+1 words per job:
//	            [0, n)          m_j
//	            [n, 2n)         R^2 mod m_j
//	            [2n, 3n)        x_j, < m_j
//	            [3n, 3n+e)      y_j, little-endian (leading zero limbs allowed)
//	            3n+e            mp_j = -m_j^-1 mod 2^32
//	z  out      n words per job: x_j^y_j mod m_j, < m_j
//	s  scratch  18n words per job: 18 slots of n words, slot k at words
//	            [k*n, (k+1)*n): the table T[0..15] (slots 0..15) and the
//	            accumulators P and Q (slots 16, 17)
//
// Launch: job tx; ty must be 0; any grid with gx*bx >= jobs (threads with
// tx >= jobs or ty > 0 do nothing).
//
// A step D = A·B·R^-1 on slots clears D and makes one merged
// multiply-reduce pass per limb b_i of B: D = (D + A·b_i + m·u) / 2^32
// with u = (d_0 + a_0·b_i)·mp mod 2^32. Iteration j of a pass loads a_j,
// d_j and m_j, forms lo + 2^32·c1 = d_j + a_j·b_i + c1 and then
// d_(j-1) + 2^32·c2 = lo + m_j·u + c2, and stores d_(j-1). Both sums are
// at most (2^32-1)^2 + 2(2^32-1) = 2^64-1, so no u64 wraps; the carries
// c1 and c2 and the top word of D (at most 1) stay in registers. For
// A, B < R every pass keeps D < A + m, so the step ends with D < R + m,
// and it subtracts m when D >= R (top word 1), which leaves D < R with
// D = A·B·R^-1 (mod m). Steps therefore take and give values below R,
// not below m. A pass rewrites D while all of A and the rest of B are
// still to be read: D must be a slot other than A and B, and no step is
// in place. A and B may be one slot (a squaring).
//
// Thread j copies x_j to P, R^2 mod m_j to Q and 1 to T[2], and performs
// 40e+13 steps: T[1] = P·Q·R^-1 (x_j in Montgomery form); T[0] =
// Q·T[2]·R^-1 (1 in Montgomery form); T[k] = T[k-1]·T[1]·R^-1 for k =
// 2..15; then, for each of the 8e four-bit digits d of y_j from the top,
// four squarings (none before the first digit) and one step by T[d], the
// accumulator starting as T[0] and then alternating between P and Q;
// finally one step by 1 (written to T[0]), whose result is at most m_j.
// It writes that result to z, less m_j if it is m_j. The steps performed
// do not depend on y_j: digit 0, leading zeros included, multiplies by
// T[0]. Only the table slot loaded and the subtractions of m depend on
// the data; nothing here is constant time.
// Preconditions: m_j odd (m_j = 1 is allowed and gives 0); x_j < m_j;
// R^2 and mp_j as above; e >= 1 and 40e+13 < 2^32; stride >= jobs;
// (18n+1)*stride < 2^32 and rl*stride < 2^32. y_j = 0 is outside the
// contract (the kernel then returns 1 mod m_j).
// Footprint of thread j: reads its whole record and scratch; writes its
// scratch and its n words of z. z, c and s must not overlap.

import (
	"math/big"
	"math/rand/v2"
	"testing"
)

// interleave returns words per job laid out with the given stride: word w
// of job j at w*stride + j, in the minimum length, with sentinel in the
// unused cells.
func interleave(jobs [][]uint32, stride int) []uint32 {
	k := len(jobs[0])
	b := fill((k-1)*stride+len(jobs), sentinel)
	for j, r := range jobs {
		for w, v := range r {
			b[w*stride+j] = v
		}
	}
	return b
}

// lane returns the cells of words [lo, lo+k) of job j.
func lane(j, stride, lo, k uint32) []uint32 {
	s := make([]uint32, k)
	for w := range s {
		s[w] = (lo+uint32(w))*stride + j
	}
	return s
}

// checkMontPow runs one MontPow launch with the given stride, in buffers
// of the minimum lengths, and compares each result with big.Int.Exp.
func checkMontPow(t *testing.T, n, e, stride int, jobs []expJob) {
	t.Helper()
	nj := len(jobs)
	rl, sl := 3*n+e+1, 18*n
	recs := make([][]uint32, nj)
	for i, j := range jobs {
		mp, rr, _ := montParams(j.m, n)
		r := append(limbs(t, j.m, n), limbs(t, rr, n)...)
		r = append(r, limbs(t, j.x, n)...)
		r = append(r, limbs(t, j.y, e)...)
		recs[i] = append(r, mp)
	}
	un, ue, uj, us := uint32(n), uint32(e), uint32(nj), uint32(stride)
	size := func(k int) int { return (k-1)*stride + nj }
	bufs := [][]uint32{fill(size(n), sentinel), interleave(recs, stride), fill(size(sl), sentinel)}
	gx := roundUp(max(nj, stride))
	work := func(tx, ty uint32) bool { return tx < uj && ty == 0 }
	res := launch(t, gx, 2, bufs, work, func(b [][]uint32, tx, ty uint32) {
		MontPow(tx, ty, b[0], b[1], b[2], un, ue, uj, us)
	})
	if !equalBufs(res[1:2], bufs[1:2]) {
		t.Fatalf("MontPow changed its records")
	}
	if nj*n*n*e <= 64 {
		checkFootprint(t, "MontPow", gx, 2, bufs, []uint32{un, ue, uj, us}, work, func(tx, ty uint32) (rd, wr [][]uint32) {
			sc := lane(tx, us, 0, uint32(sl))
			return [][]uint32{nil, lane(tx, us, 0, uint32(rl)), sc}, [][]uint32{lane(tx, us, 0, un), nil, sc}
		}, res)
	}
	for _, k := range []int{0, 2} {
		for i, v := range res[k] {
			if i%stride >= nj && v != sentinel {
				t.Fatalf("n=%d e=%d stride=%d: unused cell %d of buffer %d changed", n, e, stride, i, k)
			}
		}
	}
	for i, j := range jobs {
		got := make([]uint32, n)
		for w := range got {
			got[w] = res[0][w*stride+i]
		}
		want := new(big.Int).Exp(j.x, j.y, j.m)
		if got := value(got); got.Cmp(want) != 0 {
			t.Fatalf("n=%d e=%d stride=%d job %d: %#x^%#x mod %#x: got %#x, want %#x", n, e, stride, i, j.x, j.y, j.m, got, want)
		}
	}
}

func TestMontPow(t *testing.T) {
	r := rand.New(rand.NewPCG(7, 8))
	// exps returns exponents of e limbs: 1 (with e-1 leading zero
	// limbs), 2, 3, 15, 16, 65537, a value whose digits are zero except
	// the top and the low one, all ones, and full-width random values
	// with the top bit set.
	exps := func(e int) []*big.Int {
		full := randBits(r, 32*e)
		sparse := new(big.Int).Lsh(big.NewInt(1), uint(32*e-1))
		return []*big.Int{big.NewInt(1), big.NewInt(2), big.NewInt(3), big.NewInt(15), big.NewInt(16), big.NewInt(65537),
			sparse.SetBit(sparse, 0, 1), allOnes(32 * e), full.SetBit(full, 32*e-1, 1)}
	}
	for _, sz := range [][2]int{{1, 1}, {1, 2}, {2, 1}, {2, 2}, {2, 3}, {3, 3}, {4, 4}, {8, 1}, {8, 8}, {16, 16}} {
		n, e := sz[0], sz[1]
		var jobs []expJob
		for _, m := range moduli(r, n) {
			bases := []*big.Int{new(big.Int), big.NewInt(1), big.NewInt(2), new(big.Int).Sub(m, big.NewInt(1)), randBelow(r, m)}
			for i, y := range exps(e) {
				for k, x := range bases {
					if n >= 8 && (i+k)%3 != 0 {
						continue
					}
					jobs = append(jobs, expJob{m, new(big.Int).Mod(x, m), y})
				}
			}
		}
		// The jobs of one launch differ in modulus, base and exponent.
		// Stride: the job count, and the next multiple of 32 or more.
		checkMontPow(t, n, e, len(jobs), jobs)
		checkMontPow(t, n, e, (len(jobs)+31)/32*32+32*(n%2), jobs)
	}

	// Small launches that also run the footprint check: one job, and
	// strides above the job count.
	checkMontPow(t, 1, 1, 1, []expJob{{big.NewInt(4294967291), big.NewInt(123456789), big.NewInt(65537)}})
	checkMontPow(t, 1, 1, 5, []expJob{{big.NewInt(1), big.NewInt(0), big.NewInt(5)}, {big.NewInt(3), big.NewInt(2), big.NewInt(3)},
		{big.NewInt(4294967291), big.NewInt(123456789), big.NewInt(65537)}, {big.NewInt(4294967295), big.NewInt(4294967294), big.NewInt(0xf0f0f0f1)}})
	checkMontPow(t, 2, 2, 2, []expJob{{allOnes(64), allOnes(63), allOnes(64)}, {big.NewInt(3), big.NewInt(2), big.NewInt(1)}})
	checkMontPow(t, 2, 1, 32, []expJob{{allOnes(64), allOnes(63), big.NewInt(0x80000001)}})

	// A power that is 0 modulo m with a base that is not: the
	// accumulator is then a nonzero multiple of m, and the last step
	// gives m itself.
	for _, n := range []int{1, 2, 5} {
		p := randBits(r, 16*n)
		p.SetBit(p, 0, 1).SetBit(p, 16*n-1, 1)
		m := new(big.Int).Mul(p, p)
		pm1 := new(big.Int).Mul(p, new(big.Int).Sub(p, big.NewInt(1)))
		checkMontPow(t, n, 1, 3, []expJob{{m, p, big.NewInt(2)}, {m, pm1, big.NewInt(77)}, {m, p, big.NewInt(1)}})
	}

	// Job counts that are not a multiple of 32, each job with its own
	// modulus, base and exponent, so that a job read through another
	// job's cells gives a wrong result.
	for _, c := range [][3]int{{33, 33, 3}, {37, 64, 2}, {63, 100, 1}, {95, 96, 2}} {
		nj, stride, n := c[0], c[1], c[2]
		var jobs []expJob
		for range nj {
			m := randBits(r, 32*n)
			m.SetBit(m, 0, 1)
			jobs = append(jobs, expJob{m, randBelow(r, m), new(big.Int).Add(randBits(r, 64), big.NewInt(1))})
		}
		checkMontPow(t, n, 2, stride, jobs)
	}

	// Full-width 1024-bit and 2048-bit exponents, a repeated modulus,
	// and 2048-bit moduli with exponent 65537.
	m := moduli(r, 32)[2]
	checkMontPow(t, 32, 32, 2, []expJob{{m, randBelow(r, m), allOnes(1024)}, {m, randBelow(r, m), randBits(r, 1024)}})
	ms := moduli(r, 64)
	checkMontPow(t, 64, 64, 32, []expJob{{ms[0], randBelow(r, ms[0]), allOnes(2048)}, {ms[2], randBelow(r, ms[2]), randBits(r, 2048)},
		{ms[1], randBelow(r, ms[1]), randBits(r, 2047)}})
	var jobs []expJob
	for _, m := range ms[:3] {
		jobs = append(jobs, expJob{m, randBelow(r, m), big.NewInt(65537)})
	}
	checkMontPow(t, 64, 1, 3, jobs)
}
