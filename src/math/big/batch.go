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
	"errors"
	"runtime"
	"sync"
	"sync/atomic"
)

// batchDeviceTime accumulates, in nanoseconds, where the device stages of
// the batch entries spend their time: kernel is launch through synchronize,
// copy is host-device transfers, and pack is building device records on
// the host (including per-modulus Montgomery constants) and unpacking
// results. Only the cuda build adds to it, timing launches and transfers,
// not items; the batch benchmarks report it per operation when it is not
// zero. Session setup and CPU stages are in none of them, so host-to-host
// time minus these is the remaining overhead.
var batchDeviceTime struct{ kernel, copy, pack atomic.Int64 }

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
// of the items a device route of expBatch takes (and, in the cuda build,
// of the Miller-Rabin candidates and inversion moduli that the device
// routes take). It is a variable only so that the simulated-driver test
// run can lower it; nothing else changes it.
var expBatchMaxBits = 4096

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

// modInverseBatchTree computes modInverseBatch with a product tree: one
// inversion of the product of all items, then a backward pass down the
// tree. modMul computes the modular products of one tree level as one
// batch (see modMulBatchCPU); every other step runs on the CPU. Failures
// are isolated as described at modTree.unitSeeds, so that every item that
// has an inverse still gets it from the tree.
//
// For n = 0 and n = ±1 it calls ModInverse for each item.
func modInverseBatchTree(z, g []*Int, n *Int, modMul func(a, b []nat, m nat) []nat) []bool {
	return modInverseBatchLeaves(z, g, n, func(leaves []nat, m nat) []nat {
		return modInverseTree(leaves, m, modMul)
	})
}

// modInverseBatchLeaves computes modInverseBatch for |n| > 1 by calling
// invert once with the nonzero residues g[i] mod |n| (the leaves, in item
// order) and m = |n|, if there are any; invert must return the inverse
// modulo m of each leaf, or nil where there is none, and must not modify
// the leaves. For n = 0 and n = ±1 it calls ModInverse for each item.
func modInverseBatchLeaves(z, g []*Int, n *Int, invert func(leaves []nat, m nat) []nat) []bool {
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
	inv := invert(leaves, m)
	for k, i := range idx {
		if inv[k] != nil {
			t[i].abs, ok[i] = inv[k], true
		}
	}
	commitBatch(z, t, ok)
	return ok
}

// modInverseTree returns the inverses modulo m > 1 of the nonzero leaves
// (nil where there is none) by the product tree of modInverseBatchTree.
func modInverseTree(leaves []nat, m nat, modMul func(a, b []nat, m nat) []nat) []nat {
	stk := getStack()
	defer stk.free()
	t := newModTree(len(leaves))
	L := len(leaves)

	// Products, bottom up, one batch per level.
	prod := make([]nat, L+len(t.kids))
	copy(prod, leaves)
	for _, lv := range t.levels {
		a, b := make([]nat, len(lv)), make([]nat, len(lv))
		for k, v := range lv {
			c := t.kids[v-L]
			a[k], b[k] = prod[c[0]], prod[c[1]]
		}
		for k, d := range modMul(a, b, m) {
			prod[lv[k]] = d
		}
	}

	// Inverses, top down from the seeds, one batch per level:
	// inv(left) = inv(node)*right, inv(right) = inv(node)*left.
	inv := make([]nat, len(prod))
	seeds, seedInv, err := t.unitSeeds(stk, prod[t.root], m, modGCDInt, func() ([]nat, error) { return prod, nil })
	if err != nil {
		panic(err)
	}
	for k, v := range seeds {
		inv[v] = seedInv[k]
	}
	for l := len(t.levels) - 1; l >= 0; l-- {
		var a, b []nat
		var dst []int
		for _, v := range t.levels[l] {
			if c := t.kids[v-L]; inv[v] != nil {
				a = append(a, inv[v], inv[v])
				b = append(b, prod[c[1]], prod[c[0]])
				dst = append(dst, c[0], c[1])
			}
		}
		if len(a) > 0 {
			for k, d := range modMul(a, b, m) {
				inv[dst[k]] = d
			}
		}
	}
	return inv[:L]
}

// A modTree is the shape of the product tree of modInverseTree over L
// leaves: leaf i is node i, and inner node L+k has the children kids[k];
// levels[l] lists the inner nodes made at step l, which pairs adjacent
// nodes of the previous step and carries an odd last node up unchanged.
// The device route of modInverseBatch builds the same tree.
type modTree struct {
	kids   [][2]int
	levels [][]int
	root   int
}

func newModTree(L int) *modTree {
	t := new(modTree)
	cur := make([]int, L)
	for i := range cur {
		cur[i] = i
	}
	for len(cur) > 1 {
		var next, made []int
		for j := 0; j+1 < len(cur); j += 2 {
			v := L + len(t.kids)
			t.kids = append(t.kids, [2]int{cur[j], cur[j+1]})
			next, made = append(next, v), append(made, v)
		}
		if len(cur)%2 == 1 {
			next = append(next, cur[len(cur)-1])
		}
		t.levels, cur = append(t.levels, made), next
	}
	t.root = cur[0]
	return t
}

// unitSeeds returns the roots of the maximal subtrees of t whose products
// are units modulo m > 1 and the inverses of those products, given the root
// product and, only if that is not a unit, all node products from prods
// (prods()[v] < m is the product of node v, a leaf if v < L).
//
// A node is a unit exactly when all of its leaves are. If the root product
// P is not a unit, let g = gcd(P, m) > 1: a node x is a unit exactly when
// gcd(x mod g, g) = 1, because a prime that divides m and x divides P, so
// g. Descending from the root, below each node that is not a unit it tests
// the left child, and the right child only if the left one is not a unit
// (otherwise the right one cannot be), and descends into every child that
// is not a unit. The k seeds found are inverted together: prefix products,
// one inversion and a backward pass, about 3k modular products. For f
// non-unit leaves that is O(f log(L/f)) reductions and gcds modulo g, which
// are cheap when g is small, and k = O(f log(L/f)).
//
// gcd computes gcds and inverses (modGCDInt, or natEuclid inside a device
// session). The products and divisions use mulCPU and div only.
func (t *modTree) unitSeeds(stk *stack, root, m nat, gcd modGCD, prods func() ([]nat, error)) (seeds []int, inv []nat, err error) {
	g, x := gcd(stk, root, m, true)
	if x != nil {
		return []int{t.root}, []nat{x}, nil
	}
	prod, err := prods()
	if err != nil {
		return nil, nil, err
	}
	L := len(prod) - len(t.kids)
	var q, r nat
	unit := func(v int) bool {
		q, r = q.div(stk, r, prod[v], g)
		d, _ := gcd(stk, r, g, false)
		return len(d) == 1 && d[0] == 1
	}
	// isolate descends below node v, which is not a unit.
	var isolate func(v int)
	isolate = func(v int) {
		if v < L {
			return
		}
		c := t.kids[v-L]
		if unit(c[0]) {
			seeds = append(seeds, c[0])
		} else {
			isolate(c[0])
			if unit(c[1]) {
				seeds = append(seeds, c[1])
				return
			}
		}
		isolate(c[1])
	}
	isolate(t.root)
	if len(seeds) == 0 {
		return nil, nil, nil
	}

	var t2 nat
	mulMod := func(a, b nat) nat {
		var d nat
		t2 = t2.mulCPU(stk, a, b)
		q, d = q.div(stk, nil, t2, m)
		return d
	}
	pre := make([]nat, len(seeds)) // pre[k] = product of seeds 0..k
	pre[0] = prod[seeds[0]]
	for k := 1; k < len(seeds); k++ {
		pre[k] = mulMod(pre[k-1], prod[seeds[k]])
	}
	if _, x = gcd(stk, pre[len(seeds)-1], m, true); x == nil {
		return nil, nil, errNotUnit // only if prods were wrong
	}
	inv = make([]nat, len(seeds))
	for k := len(seeds) - 1; k > 0; k-- {
		inv[k] = mulMod(x, pre[k-1])
		x = mulMod(x, prod[seeds[k]])
	}
	inv[0] = x
	return seeds, inv, nil
}

var errNotUnit = errors.New("math/big: a product of units is not a unit")

// A modGCD returns g = gcd(a, m) for 0 <= a < m, m > 1 and, if inv is set
// and g = 1, the inverse of a modulo m (otherwise nil).
type modGCD func(stk *stack, a, m nat, inv bool) (g, x nat)

// modGCDInt is a modGCD that uses Int.GCD (Lehmer's algorithm).
func modGCDInt(stk *stack, a, m nat, inv bool) (g, x nat) {
	var xi *Int
	if inv {
		xi = new(Int)
	}
	gi := new(Int).GCD(xi, nil, &Int{abs: a}, &Int{abs: m})
	if !inv || len(gi.abs) != 1 || gi.abs[0] != 1 {
		return gi.abs, nil
	}
	if xi.neg {
		return gi.abs, nat(nil).sub(m, xi.abs)
	}
	return gi.abs, xi.abs
}

// natEuclid is a modGCD by the extended Euclidean algorithm. It uses only
// nat operations that no build sends to a device (mulCPU, addCPU, sub,
// div), so that it can run inside a device session, where a nested device
// call cannot; it is slower than modGCDInt.
func natEuclid(stk *stack, a, m nat, inv bool) (g, x nat) {
	// r0 = t0·a and r1 = t1·a modulo m, with signed t = (abs, neg).
	r0, r1 := nat(nil).set(m), nat(nil).set(a)
	var t0, t1, t2, qt, q, r nat
	t1 = t1.setWord(1)
	var n0, n1, n2 bool
	for len(r1) > 0 {
		q, r = q.div(stk, r, r0, r1)
		r0, r1, r = r1, r, r0
		if !inv {
			continue
		}
		// t2 = t0 - q·t1
		qt = qt.mulCPU(stk, q, t1)
		switch {
		case n0 != n1:
			t2, n2 = t2.addCPU(t0, qt), n0
		case t0.cmp(qt) >= 0:
			t2, n2 = t2.sub(t0, qt), n0
		default:
			t2, n2 = t2.sub(qt, t0), !n0
		}
		t0, t1, t2 = t1, t2, t0
		n0, n1 = n1, n2
	}
	if !inv || len(r0) != 1 || r0[0] != 1 {
		return r0, nil
	}
	if n0 && len(t0) > 0 {
		return r0, nat(nil).sub(m, t0)
	}
	return r0, nat(nil).set(t0)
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
