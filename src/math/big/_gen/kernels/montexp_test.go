// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernels

// MontExp(tx, ty uint32, z, c, s []uint32, n, e, jobs uint32)
//
// Whole modular exponentiations x_j^y_j mod m_j, one per thread, for odd
// moduli m_j < R = 2^(32n) (n >= 1 limbs) and exponents of e >= 1 limbs.
//
//	c  in       jobs records of rl = 3n+e+1 words; record j at c[j*rl:]:
//	            [0, n)          m_j
//	            [n, 2n)         R^2 mod m_j
//	            [2n, 3n)        x_j, < m_j
//	            [3n, 3n+e)      y_j, little-endian (leading zero limbs allowed)
//	            3n+e            mp_j = -m_j^-1 mod 2^32
//	z  out      jobs*n: x_j^y_j mod m_j = z[j*n : (j+1)*n], < m_j
//	s  scratch  jobs*(5n+1): thread j uses s[j*(5n+1) : (j+1)*(5n+1)] as
//	            slots X, Y, ONE, A of n words and T of n+1 words
//
// Launch: job tx; ty must be 0; any grid with gx*bx >= jobs (threads with
// ty > 0 do nothing). Thread j copies x_j to X and R^2 mod m_j to Y, sets
// ONE = 1, and performs 64e+3 Montgomery steps with a single CIOS
// multiply-and-conditional-subtract (as MontMul, operands and destination
// in its scratch, accumulator T): X = X·Y·R^-1 (x_j in Montgomery form);
// A = ONE·Y·R^-1 (= R mod m_j); for each of the 32e exponent bits from the
// top, A = A·A·R^-1 and, if the bit is set, A = A·X·R^-1; finally
// A = A·ONE·R^-1. It then copies A to z. Every step has operands with
// product < m_j·R, so each result is fully reduced (< m_j).
// Preconditions: m_j odd (m_j = 1 is allowed and gives 0); x_j < m_j;
// R^2 and mp_j as above; e >= 1 and 64e+3 < 2^32; buffer lengths at least
// as above, all < 2^32. y_j = 0 is outside the contract (the kernel then
// returns 1 mod m_j).
// Footprint of thread j: reads its whole record and scratch; writes its
// scratch and z[j*n : (j+1)*n].

import (
	"math/big"
	"math/rand/v2"
	"testing"
)

type expJob struct{ m, x, y *big.Int }

// checkMontExp runs one MontExp launch and compares each result with
// big.Int.Exp.
func checkMontExp(t *testing.T, n, e int, jobs []expJob) {
	t.Helper()
	nj := len(jobs)
	rl := 3*n + e + 1
	var c []uint32
	for _, j := range jobs {
		mp, rr, _ := montParams(j.m, n)
		c = append(c, limbs(t, j.m, n)...)
		c = append(c, limbs(t, rr, n)...)
		c = append(c, limbs(t, j.x, n)...)
		c = append(c, limbs(t, j.y, e)...)
		c = append(c, mp)
	}
	un, ue, uj, sl := uint32(n), uint32(e), uint32(nj), uint32(5*n+1)
	bufs := [][]uint32{fill(nj*n, sentinel), c, fill(nj*(5*n+1), sentinel)}
	gx := roundUp(nj)
	work := func(tx, ty uint32) bool { return tx < uj && ty == 0 }
	res := launch(t, gx, 2, bufs, work, func(b [][]uint32, tx, ty uint32) {
		MontExp(tx, ty, b[0], b[1], b[2], un, ue, uj)
	})
	if !equalBufs(res[1:2], bufs[1:2]) {
		t.Fatalf("MontExp changed its records")
	}
	if nj*n*n*e <= 256 {
		checkFootprint(t, "MontExp", gx, 2, bufs, []uint32{un, ue, uj}, work, func(tx, ty uint32) (rd, wr [][]uint32) {
			sc := span(tx*sl, sl)
			return [][]uint32{nil, span(tx*uint32(rl), uint32(rl)), sc}, [][]uint32{span(tx*un, un), nil, sc}
		}, res)
	}
	for i, j := range jobs {
		want := new(big.Int).Exp(j.x, j.y, j.m)
		if got := value(res[0][i*n : (i+1)*n]); got.Cmp(want) != 0 {
			t.Fatalf("n=%d e=%d: %#x^%#x mod %#x: got %#x, want %#x", n, e, j.x, j.y, j.m, got, want)
		}
	}
}

func TestMontExp(t *testing.T) {
	r := rand.New(rand.NewPCG(5, 6))
	// exps returns exponents of e limbs: 1 (with e-1 leading zero
	// limbs), 2, 3, 65537, all ones and full-width random values with the
	// top bit set.
	exps := func(e int) []*big.Int {
		full := randBits(r, 32*e)
		return []*big.Int{big.NewInt(1), big.NewInt(2), big.NewInt(3), big.NewInt(65537),
			allOnes(32 * e), full.SetBit(full, 32*e-1, 1)}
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
		checkMontExp(t, n, e, jobs)
	}

	// Small launches that also run the footprint check.
	checkMontExp(t, 1, 1, []expJob{{big.NewInt(1), big.NewInt(0), big.NewInt(5)}, {big.NewInt(3), big.NewInt(2), big.NewInt(3)},
		{big.NewInt(4294967291), big.NewInt(123456789), big.NewInt(65537)}})
	checkMontExp(t, 2, 2, []expJob{{allOnes(64), allOnes(63), allOnes(64)}, {big.NewInt(3), big.NewInt(2), big.NewInt(1)}})

	// Full-width 1024-bit exponents, a repeated modulus, and 2048-bit
	// moduli with exponent 65537.
	m := moduli(r, 32)[2]
	checkMontExp(t, 32, 32, []expJob{{m, randBelow(r, m), allOnes(1024)}, {m, randBelow(r, m), randBits(r, 1024)}})
	var jobs []expJob
	for _, m := range moduli(r, 64)[:3] {
		jobs = append(jobs, expJob{m, randBelow(r, m), big.NewInt(65537)})
	}
	checkMontExp(t, 64, 1, jobs)
}
