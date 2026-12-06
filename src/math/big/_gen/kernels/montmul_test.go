// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernels

// MontMul(tx, ty uint32, p, a, b, d, m, s []uint32, mp, n, jobs uint32)
//
// Montgomery products under one common odd modulus m < R = 2^(32n),
// n >= 1 limbs, with mp = -m^-1 mod 2^32.
//
//	p  in/out   slots of n limbs: slot k = p[k*n : (k+1)*n]
//	a  in       jobs slot numbers (first operand A_t = slot a[t])
//	b  in       jobs slot numbers (second operand B_t = slot b[t])
//	d  in       jobs slot numbers (destination)
//	m  in       n limbs
//	s  scratch  jobs*(n+1): thread t uses s[t*(n+1) : (t+1)*(n+1)]
//
// Launch: job tx; ty must be 0; any grid with gx*bx >= jobs (threads with
// ty > 0 do nothing). Thread t sets slot d[t] to A_t·B_t·R^-1 mod m, fully
// reduced (< m), by word-serial Montgomery multiplication (CIOS) into its
// scratch followed by one conditional subtraction of m.
// Preconditions: A_t, B_t < R and A_t·B_t < m·R (for example A_t, B_t < m),
// which keeps the final accumulator below 2m; every slot number < len(p)/n; d
// is injective; no d[t] equals any a[u] or b[u]. a[t] == b[t] (squaring)
// and sources shared between threads are allowed. len(p) <= 2^32 and
// jobs*(n+1) < 2^32 (at 2^32 the last thread's scratch bound wraps to 0
// and its scratch is not cleared); p and s overlap no other buffer.
// Footprint of thread t: reads a[t], b[t], d[t], slots a[t] and b[t], all
// of m, and its scratch; writes slot d[t] and its scratch.

import (
	"math/big"
	"math/rand/v2"
	"slices"
	"testing"
)

// montRef returns x·y·R^-1 mod m for R = 2^(32n).
func montRef(x, y, m *big.Int, n int) *big.Int {
	if m.Cmp(big.NewInt(1)) == 0 {
		return new(big.Int)
	}
	r := new(big.Int).Lsh(big.NewInt(1), uint(32*n))
	rinv := new(big.Int).ModInverse(r, m)
	z := new(big.Int).Mul(x, y)
	z.Mul(z, rinv)
	return z.Mod(z, m)
}

// checkMontMul runs one MontMul launch with job t computing slot
// vals[ab[t][0]] times slot vals[ab[t][1]] into a fresh slot.
func checkMontMul(t *testing.T, r *rand.Rand, m *big.Int, n int, vals []*big.Int, ab [][2]int) {
	t.Helper()
	jobs, nv := len(ab), len(vals)
	mp, _, _ := montParams(m, n)
	var p []uint32
	for _, v := range vals {
		p = append(p, limbs(t, v, n)...)
	}
	// Destination slots in shuffled order after the sources, plus one
	// unused slot at the end.
	p = append(p, fill((jobs+1)*n, sentinel)...)
	a, b, d := make([]uint32, jobs), make([]uint32, jobs), make([]uint32, jobs)
	for i, k := range r.Perm(jobs) {
		a[i], b[i], d[i] = uint32(ab[i][0]), uint32(ab[i][1]), uint32(nv+k)
	}
	un, uj := uint32(n), uint32(jobs)
	bufs := [][]uint32{p, a, b, d, limbs(t, m, n), fill(jobs*(n+1), sentinel)}
	gx := roundUp(jobs)
	work := func(tx, ty uint32) bool { return tx < uj && ty == 0 }
	res := launch(t, gx, 2, bufs, work, func(b [][]uint32, tx, ty uint32) {
		MontMul(tx, ty, b[0], b[1], b[2], b[3], b[4], b[5], mp, un, uj)
	})
	if !slices.Equal(res[0][:nv*n], p[:nv*n]) || !slices.Equal(res[0][(nv+jobs)*n:], p[(nv+jobs)*n:]) || !equalBufs(res[1:5], bufs[1:5]) {
		t.Fatalf("MontMul changed a cell outside its destinations and scratch")
	}
	if jobs*n*n <= 4096 {
		checkFootprint(t, "MontMul", gx, 2, bufs, []uint32{mp, un, uj}, work, func(tx, ty uint32) (rd, wr [][]uint32) {
			pa, pb, pd := span(a[tx]*un, un), span(b[tx]*un, un), span(d[tx]*un, un)
			sc := span(tx*(un+1), un+1)
			return [][]uint32{append(pa, pb...), {tx}, {tx}, {tx}, span(0, un), sc},
				[][]uint32{pd, nil, nil, nil, nil, sc}
		}, res)
	}
	for i := range jobs {
		x, y := vals[a[i]], vals[b[i]]
		want := montRef(x, y, m, n)
		if got := value(res[0][d[i]*un : (d[i]+1)*un]); got.Cmp(want) != 0 {
			t.Fatalf("n=%d m=%#x: %#x·%#x·R^-1: got %#x, want %#x", n, m, x, y, got, want)
		}
	}
}

// moduli returns odd test moduli of n limbs at most: the smallest ones,
// all-ones values, values with the top bit set, and values with leading
// zero limbs.
func moduli(r *rand.Rand, n int) []*big.Int {
	odd := func(v *big.Int) *big.Int { return v.SetBit(v, 0, 1) }
	top := func(v *big.Int) *big.Int { return v.SetBit(v, 32*n-1, 1) }
	ms := []*big.Int{allOnes(32 * n), odd(top(new(big.Int))), odd(top(randBits(r, 32*n)))}
	if n == 1 {
		ms = append(ms, big.NewInt(1), big.NewInt(3), big.NewInt(5), big.NewInt(4294967291))
	} else {
		ms = append(ms, big.NewInt(3), allOnes(32*(n-1)), odd(randBits(r, 32*n-40)))
	}
	return ms
}

func TestMontMul(t *testing.T) {
	r := rand.New(rand.NewPCG(3, 4))
	for _, n := range []int{1, 2, 3, 4, 7, 8, 16, 33, 64} {
		for _, m := range moduli(r, n) {
			_, rr, rm := montParams(m, n)
			mm1 := new(big.Int).Sub(m, big.NewInt(1))
			vals := []*big.Int{new(big.Int), big.NewInt(1), mm1, rm, rr}
			for range 4 {
				vals = append(vals, randBelow(r, m))
			}
			for i, v := range vals {
				vals[i] = new(big.Int).Mod(v, m)
			}
			nv := len(vals)
			// Operands B >= m with A·B < m·R: R-1 (all ones) and R-2.
			vals = append(vals, allOnes(32*n), new(big.Int).Sub(allOnes(32*n), big.NewInt(1)))
			var ab [][2]int
			for i := range nv {
				ab = append(ab, [2]int{i, i}, [2]int{i, nv}, [2]int{i, nv + 1}, [2]int{i, r.IntN(nv)})
			}
			ab = append(ab, [2]int{2, 2}, [2]int{2, 2}, [2]int{nv, 2})
			if n > 16 {
				ab = ab[:12]
			}
			checkMontMul(t, r, m, n, vals, ab)
		}
	}
}
