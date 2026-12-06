// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// CPU implementations of the experimental batch entry points.
//
// The entries mulBatch, mulPairsBatch, expBatch, probablyPrimeBatch and
// modInverseBatch are selected by build constraint like nat.add: the
// default build calls the CPU implementations below directly, and only the
// cuda build considers eligibility or a device.
//
// Item i of a batch has exactly the result and failure behaviour of the
// scalar call it replaces. A batch reads all of its inputs before it writes
// any output, and then writes the outputs in increasing index order; a
// failed item writes nothing. So an output may be the same *Int as any input
// of any item (the result is computed from the original input values), and
// if several items share an output, the last successful one wins. This
// equals the loop of scalar calls whenever no output is an input of a later
// item. An entry whose slices differ in length panics before writing.

package big

import (
	"runtime"
	"sync"
	"sync/atomic"
)

// checkBatch panics unless every slice in s has length n.
func checkBatch(n int, s ...[]*Int) {
	for _, s := range s {
		if len(s) != n {
			panic("math/big: batch length mismatch")
		}
	}
}

// commitBatch sets z[i] to t[i] for every i with ok == nil or ok[i],
// in increasing order of i.
func commitBatch(z []*Int, t []Int, ok []bool) {
	for i := range z {
		if ok == nil || ok[i] {
			z[i].Set(&t[i])
		}
	}
}

// intPtrs returns pointers to the elements of t.
func intPtrs(t []Int) []*Int {
	p := make([]*Int, len(t))
	for i := range t {
		p[i] = &t[i]
	}
	return p
}

// mulBatchStage returns t with t[i] = x[i]*y[i] as computed by [Int.Mul]
// (x[i] == y[i] selects squaring), on the CPU. It only reads x and y.
// The results share one allocation and must be copied out (commitBatch),
// not retained.
func mulBatchStage(x, y []*Int) []Int {
	checkBatch(len(x), y)
	size := 0
	for i := range x {
		size += len(x[i].abs) + len(y[i].abs)
	}
	buf := make(nat, size)
	t := make([]Int, len(x))
	stk := getStack()
	defer stk.free()
	for i := range x {
		w := len(x[i].abs) + len(y[i].abs)
		// Cap each item's storage at its own end, so that no
		// two items' results share an underlying array end
		// (see alias) and no result outgrows its slot.
		t[i].abs = buf[:0:w]
		buf = buf[w:]
		t[i].mulCPU(stk, x[i], y[i])
	}
	return t
}

// mulBatchCPU is the CPU implementation of mulBatch:
// z[i].Mul(x[i], y[i]) for every i.
func mulBatchCPU(z, x, y []*Int) {
	checkBatch(len(z), x, y)
	commitBatch(z, mulBatchStage(x, y), nil)
}

// mulPairsBatchCPU is the CPU implementation of mulPairsBatch:
// z[i] = (a[i]*b[i]) * (c[i]*d[i]) as computed by
// z[i].Mul(new(Int).Mul(a[i], b[i]), new(Int).Mul(c[i], d[i])),
// using two levels of batch products.
func mulPairsBatchCPU(z, a, b, c, d []*Int) {
	checkBatch(len(z), a, b, c, d)
	ab := mulBatchStage(a, b)
	cd := mulBatchStage(c, d)
	commitBatch(z, mulBatchStage(intPtrs(ab), intPtrs(cd)), nil)
}

// expBatchMaxBits bounds the bit lengths of the modulus and the exponent
// of the items a device route of expBatch takes.
const expBatchMaxBits = 4096

// expBatchEligible reports whether z.Exp(x, y, m) is in the domain a device
// route of expBatch takes: an odd modulus m > 1, an exponent y > 0, a base
// 0 <= x < m, and m and y of at most expBatchMaxBits bits. Such an item
// always succeeds. Every other item (nil, zero, negative or even modulus,
// y <= 0, negative base, base >= m) stays on the CPU.
func expBatchEligible(x, y, m *Int) bool {
	return m != nil && !m.neg && len(m.abs) > 0 && m.abs[0]&1 == 1 && m.abs.cmp(natOne) > 0 &&
		m.abs.bitLen() <= expBatchMaxBits &&
		!y.neg && len(y.abs) > 0 && y.abs.bitLen() <= expBatchMaxBits &&
		!x.neg && x.abs.cmp(m.abs) < 0
}

// expBatchCPU is the CPU implementation of expBatch.
func expBatchCPU(z, x, y, m []*Int) []bool {
	return expBatchStaged(z, x, y, m, nil)
}

// expBatchStaged computes expBatch. If dev is not nil, it is called once
// with the indices of the eligible items (expBatchEligible), in increasing
// order; it must either set t[i] = x[i]**y[i] mod m[i] for every listed i
// and report true, or report false, in which case those items are
// computed on the CPU. All other items are computed on the CPU. Outputs
// are written only after every item has been computed. ok[i] is false
// exactly when z[i].Exp(x[i], y[i], m[i]) would return nil.
func expBatchStaged(z, x, y, m []*Int, dev func(t []Int, idx []int) bool) []bool {
	checkBatch(len(z), x, y, m)
	t := make([]Int, len(z))
	ok := make([]bool, len(z))
	cpu := make([]bool, len(z))
	for i := range cpu {
		cpu[i] = true
	}
	if dev != nil {
		var idx []int
		for i := range z {
			if expBatchEligible(x[i], y[i], m[i]) {
				idx = append(idx, i)
			}
		}
		if len(idx) > 0 && dev(t, idx) {
			for _, i := range idx {
				cpu[i], ok[i] = false, true
			}
		}
	}
	for i := range z {
		if cpu[i] {
			ok[i] = t[i].Exp(x[i], y[i], m[i]) != nil
		}
	}
	commitBatch(z, t, ok)
	return ok
}

// millerRabinJob is the Miller-Rabin stage input for one candidate that
// passed the filters of ProbablyPrime: the candidate n with n-1 = q<<k
// (embedded), and the bases of probablyPrimeMillerRabin in round order,
// the last one being the forced base 2.
type millerRabinJob struct {
	millerRabin
	bases []nat
}

// rounds reports whether j.n passes the rounds for all of j.bases,
// as probablyPrimeMillerRabin does.
func (j *millerRabinJob) rounds(stk *stack) bool {
	for _, x := range j.bases {
		if !j.round(stk, x) {
			return false
		}
	}
	return true
}

// millerRabinJobs returns the Miller-Rabin jobs for x[i], i in idx, with
// the reps bases of probablyPrimeMillerRabin(reps, true) each.
func millerRabinJobs(x []*Int, idx []int, reps int) []millerRabinJob {
	jobs := make([]millerRabinJob, len(idx))
	for j, i := range idx {
		job := &jobs[j]
		job.millerRabin = x[i].abs.millerRabinSetup()
		g := job.newBases()
		job.bases = make([]nat, reps)
		for r := range job.bases {
			job.bases[r] = g.next(nil, r == reps-1)
		}
	}
	return jobs
}

// millerRabinStageCPU is the CPU Miller-Rabin stage of probablyPrimeBatch.
func millerRabinStageCPU(jobs []millerRabinJob) []bool {
	stk := getStack()
	defer stk.free()
	pass := make([]bool, len(jobs))
	for j := range jobs {
		pass[j] = jobs[j].rounds(stk)
	}
	return pass
}

// probablyPrimeBatchCPU is the CPU implementation of probablyPrimeBatch.
func probablyPrimeBatchCPU(x []*Int, n int) []bool {
	return probablyPrimeBatchStages(x, n, millerRabinStageCPU)
}

// probablyPrimeBatchStages computes probablyPrimeBatch in stages: the filters
// of ProbablyPrime, compaction of the undecided candidates into Miller-Rabin
// jobs with n+1 rounds each, mrStage, and the unchanged Lucas test on the
// CPU for the candidates that pass mrStage. mrStage must report, for each
// job, whether the candidate passes all its rounds (millerRabinJob.rounds).
// Item i equals x[i].ProbablyPrime(n).
func probablyPrimeBatchStages(x []*Int, n int, mrStage func([]millerRabinJob) []bool) []bool {
	if n < 0 {
		panic("negative n for ProbablyPrime")
	}
	res := make([]bool, len(x))
	var idx []int
	for i, xi := range x {
		if prime, done := xi.probablyPrimeFilter(); done {
			res[i] = prime
		} else {
			idx = append(idx, i)
		}
	}
	if len(idx) == 0 {
		return res
	}
	pass := mrStage(millerRabinJobs(x, idx, n+1))
	stk := getStack()
	defer stk.free()
	for j, i := range idx {
		res[i] = pass[j] && x[i].abs.probablyPrimeLucas(stk)
	}
	return res
}

// modInverseBatchIndependent computes modInverseBatch with independent
// ModInverse calls.
func modInverseBatchIndependent(z, g []*Int, n *Int) []bool {
	checkBatch(len(z), g)
	t := make([]Int, len(z))
	ok := make([]bool, len(z))
	for i := range g {
		ok[i] = t[i].ModInverse(g[i], n) != nil
	}
	commitBatch(z, t, ok)
	return ok
}

// modInverseBatchCPU is the CPU implementation of modInverseBatch:
// the batch algorithm with CPU modular multiplications.
func modInverseBatchCPU(z, g []*Int, n *Int) []bool {
	return modInverseBatchTree(z, g, n, modMulBatchCPU)
}

// modMulBatchCPU returns d with d[i] = a[i]*b[i] mod m,
// for a[i], b[i] < m; the results are freshly allocated.
func modMulBatchCPU(a, b []nat, m nat) []nat {
	stk := getStack()
	defer stk.free()
	d := make([]nat, len(a))
	var t, q nat
	for i := range a {
		t = t.mulCPU(stk, a[i], b[i])
		q, d[i] = q.div(stk, nil, t, m)
	}
	return d
}

// modInverseOrNil returns the inverse of a modulo m > 1, or nil if there is none.
func modInverseOrNil(a, m nat) nat {
	if inv := new(Int).ModInverse(&Int{abs: a}, &Int{abs: m}); inv != nil {
		return inv.abs
	}
	return nil
}

// modInverseBatchTree computes modInverseBatch with a product tree: one
// inversion of the product of all items, then a backward pass down the
// tree. modMul computes the modular products of one tree level as one
// batch (see modMulBatchCPU); every other step runs on the CPU.
//
// A node is a unit modulo |n| exactly when all of its leaves are. When a
// node is not a unit, its children are inverted on their own (the right
// child only if the left one is a unit, as then it cannot be), so that
// failures are isolated down to the leaves and every other item still gets
// its inverse from the tree. Each non-unit item costs up to two extra
// ModInverse calls per tree level.
//
// For n = 0 and n = ±1 it calls ModInverse for each item.
func modInverseBatchTree(z, g []*Int, n *Int, modMul func(a, b []nat, m nat) []nat) []bool {
	checkBatch(len(z), g)
	m := n.abs
	if m.cmp(natOne) <= 0 {
		// n == 0 panics for negative g like ModInverse, and has
		// inverses only for g = 1; n == ±1 maps every g to 0.
		return modInverseBatchIndependent(z, g, n)
	}

	// Leaves: g mod |n| (ModInverse reduces negative g in the same way;
	// inverses are unique in [0, |n|)). Zero is not a unit modulo |n| > 1.
	var leaves []nat
	var idx []int
	for i, gi := range g {
		r := gi.abs
		if gi.neg || r.cmp(m) >= 0 {
			r = new(Int).Mod(gi, n).abs
		}
		if len(r) > 0 {
			leaves = append(leaves, r)
			idx = append(idx, i)
		}
	}
	t := make([]Int, len(z))
	ok := make([]bool, len(z))
	if len(leaves) == 0 {
		return ok
	}

	// Product tree, bottom up: levels[l+1][j] = levels[l][2j] * levels[l][2j+1]
	// mod |n|; an odd last node is carried up unchanged.
	levels := [][]nat{leaves}
	for cur := leaves; len(cur) > 1; {
		h := len(cur) / 2
		a, b := make([]nat, h), make([]nat, h)
		for j := range h {
			a[j], b[j] = cur[2*j], cur[2*j+1]
		}
		next := modMul(a, b, m)
		if len(cur)%2 == 1 {
			next = append(next, cur[len(cur)-1])
		}
		levels = append(levels, next)
		cur = next
	}

	// Backward pass, top down. inv[j] is the inverse of node j of the
	// current level, or nil if that node is not a unit.
	inv := []nat{modInverseOrNil(levels[len(levels)-1][0], m)}
	for l := len(levels) - 1; l > 0; l-- {
		cur, child := levels[l], levels[l-1]
		next := make([]nat, len(child))
		// One batch: inv(left) = inv(node)*right, inv(right) = inv(node)*left.
		var a, b []nat
		var dst []int
		for j := range cur {
			c := 2 * j
			switch {
			case c+1 == len(child):
				next[c] = inv[j] // carried
			case inv[j] != nil:
				a = append(a, inv[j], inv[j])
				b = append(b, child[c+1], child[c])
				dst = append(dst, c, c+1)
			}
		}
		if len(a) > 0 {
			for k, d := range modMul(a, b, m) {
				next[dst[k]] = d
			}
		}
		// Isolate failures below the nodes that are not units.
		for j := range cur {
			if c := 2 * j; inv[j] == nil && c+1 < len(child) {
				next[c] = modInverseOrNil(child[c], m)
				if next[c] == nil {
					next[c+1] = modInverseOrNil(child[c+1], m)
				}
			}
		}
		inv = next
	}

	for k, i := range idx {
		if inv[k] != nil {
			t[i].abs, ok[i] = inv[k], true
		}
	}
	commitBatch(z, t, ok)
	return ok
}

// parallelBatch calls f(lo, hi) for disjoint ranges covering [0, n) on up to
// GOMAXPROCS goroutines, and returns when all calls have returned. Calls
// run concurrently, so f must not write anything another range uses
// (in particular, no two indices may share an output).
func parallelBatch(n int, f func(lo, hi int)) {
	w := min(runtime.GOMAXPROCS(0), n)
	if w <= 1 {
		if n > 0 {
			f(0, n)
		}
		return
	}
	// Hand out chunks dynamically: item costs can differ widely
	// (for example primes versus easy composites).
	chunk := max(1, n/(8*w))
	var next atomic.Int64
	var wg sync.WaitGroup
	for range w {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				hi := int(next.Add(int64(chunk)))
				lo := hi - chunk
				if lo >= n {
					return
				}
				f(lo, min(hi, n))
			}
		}()
	}
	wg.Wait()
}
