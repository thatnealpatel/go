// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

import "time"

// modInverseTreeDevice returns the inverses modulo m of the nonzero leaves
// (nil where there is none), as modInverseTree, with the product tree
// resident in device memory and every modular product a montmul job.
//
// The values live in one buffer of n-limb slots (R = 2^(32n)):
//
//	0                   R^2 mod m
//	1                   1
//	2 .. L+1            the leaves; later their inverses (outputs)
//	L+2 .. 3L           node products in Montgomery form (xR mod m): the
//	                    L leaves, then the L-1 inner nodes
//	3L+1 .. 5L-1        node inverses in Montgomery form
//
// The host uploads slots 0 to L+1 once. Phase 1 converts the leaves to
// Montgomery form and multiplies up the tree, one launch per level, and
// downloads only the root product. The CPU inverts it (in Montgomery form:
// (pR)^-1 R^2 = p^-1 R) and uploads that seed. Phase 2 multiplies down the
// tree (inv(left) = inv(node)·right, inv(right) = inv(node)·left), one
// launch per level, converts the leaves' inverses out of Montgomery form
// (a product with 1), and downloads the outputs once. Each phase uploads
// its index arrays in one copy, and launches its levels back to back on
// the stream with one synchronization.
//
// Failure isolation: if the root product is not a unit, phase 1 also
// downloads every node product (one copy of 2L-1 slots), and the CPU finds
// the maximal unit subtrees and inverts their products together exactly as
// the CPU tree does (modTree.unitSeeds, with natEuclid); they seed phase 2,
// which then runs only below them. For f non-unit leaves the extra cost is
// that download, one gcd with m, O(f log(L/f)) reductions and gcds modulo
// g = gcd(root, m), and about 4k CPU modular products for k = O(f log(L/f))
// seeds.
//
// Each launch writes slots no other job of the launch writes or reads (the
// montmul launch contract), and every operand is below m (fully reduced),
// which meets its operand bound. Trees that do not fit in cudaPassWords
// device words stay on the CPU.
func modInverseTreeDevice(leaves []nat, m nat) ([]nat, bool) {
	if m[0]&1 == 0 || m.bitLen() > expBatchMaxBits || cudaDriverMissing() {
		return nil, false
	}
	start := time.Now()
	dt := &cudaStageTime{}
	stk := getStack()
	defer stk.free()
	mc := newCudaMont(stk, m, false)
	n, L := mc.n, len(leaves)

	// The tree of modInverseTree: leaf i is node i, inner node L+k has
	// children kids[k], levels[l] lists the inner nodes made at step l.
	tree := newModTree(L)
	kids, levels, root := tree.kids, tree.levels, tree.root

	const slotRR, slotOne = 0, 1
	raw := func(i int) int { return 2 + i }
	prod := func(v int) int { return 2 + L + v }
	invBase := 2 + L + 2*L - 1
	slots := invBase + 2*L - 1
	// montmul indices reach slots*n and jobs*(n+1) with jobs <= L.
	pWords, sWords := slots*n, L*(n+1)
	if pWords+sWords+n+15*L > cudaPassWords || checkU32("montmul", n, pWords, sWords) != nil {
		return nil, false
	}

	// A schedule is the index arrays of a phase's launches, each a, b, d.
	type launch struct{ off, jobs int }
	type schedule struct {
		idx []uint32
		ls  []launch
	}
	add := func(s *schedule, a, b, d []int) {
		s.ls = append(s.ls, launch{len(s.idx), len(a)})
		for _, v := range [][]int{a, b, d} {
			for _, x := range v {
				s.idx = append(s.idx, uint32(x))
			}
		}
	}
	var up schedule
	a, b, d := make([]int, L), make([]int, L), make([]int, L)
	for i := range L {
		a[i], b[i], d[i] = raw(i), slotRR, prod(i)
	}
	add(&up, a, b, d)
	for _, lv := range levels {
		a, b, d := a[:0], b[:0], d[:0]
		for _, v := range lv {
			k := kids[v-L]
			a, b, d = append(a, prod(k[0])), append(b, prod(k[1])), append(d, prod(v))
		}
		add(&up, a, b, d)
	}
	host := make([]uint32, (2+L)*n)
	putLimbs32(host[slotRR*n:(slotRR+1)*n], mc.rr)
	host[slotOne*n] = 1
	for i, x := range leaves {
		putLimbs32(host[raw(i)*n:(raw(i)+1)*n], x)
	}
	mLimbs := make([]uint32, n)
	putLimbs32(mLimbs, m)
	addSince(&dt.pack, start)

	inv := make([]nat, L)
	err := cudaRun(func(w *cudaWorker) error {
		fn, err := w.function(montMulPTX, "montmul")
		if err != nil {
			return err
		}
		var p, mb, s cudaMem
		for _, v := range []struct {
			m     *cudaMem
			words int
		}{{&p, pWords}, {&mb, n}, {&s, sWords}} {
			if *v.m, err = w.alloc(v.words); err != nil {
				return err
			}
		}
		// run uploads the index arrays of sc and runs its launches.
		run := func(sc *schedule) error {
			t := time.Now()
			ib, err := w.alloc(len(sc.idx))
			if err != nil {
				return err
			}
			if err := w.copyIn(ib, sc.idx); err != nil {
				return err
			}
			addSince(&dt.copy, t)
			t = time.Now()
			for _, l := range sc.ls {
				grid, block := cudaGrid(l.jobs)
				err := w.launch(fn, grid, block, cudaPtr(p),
					cudaPtr(modView(ib, l.off, l.jobs)),
					cudaPtr(modView(ib, l.off+l.jobs, l.jobs)),
					cudaPtr(modView(ib, l.off+2*l.jobs, l.jobs)),
					cudaPtr(mb), cudaPtr(s), cudaU32(mc.mp), cudaU32(uint32(n)), cudaU32(uint32(l.jobs)))
				if err != nil {
					return err
				}
			}
			if err := w.sync(); err != nil {
				return err
			}
			addSince(&dt.kernel, t)
			return nil
		}
		// download returns the values of count slots from slot first.
		download := func(first, count int) ([]nat, error) {
			t := time.Now()
			out := make([]uint32, count*n)
			if err := w.copyOut(out, modView(p, first*n, count*n)); err != nil {
				return nil, err
			}
			addSince(&dt.copy, t)
			t = time.Now()
			defer addSince(&dt.pack, t)
			nw := (n + 1) / 2
			buf := make(nat, count*nw)
			v := make([]nat, count)
			for k := range v {
				v[k] = natFromLimbs32(buf[k*nw:(k+1)*nw:(k+1)*nw], out[k*n:(k+1)*n])
				if v[k].cmp(m) >= 0 {
					return nil, errCUDAResult
				}
			}
			return v, nil
		}

		t := time.Now()
		if err := w.copyIn(modView(p, 0, len(host)), host); err != nil {
			return err
		}
		if err := w.copyIn(mb, mLimbs); err != nil {
			return err
		}
		addSince(&dt.copy, t)
		if err := run(&up); err != nil {
			return err
		}
		top, err := download(prod(root), 1)
		if err != nil {
			return err
		}

		// Seeds: the roots of the maximal unit subtrees and the inverses
		// (pR)^-1 of their products pR mod m, isolated as by the CPU tree
		// (modTree.unitSeeds). This CPU work runs inside the session (on
		// its worker thread), so it uses natEuclid and nat operations that
		// the cuda build never sends to a device: a nested device call
		// (such as nat.add from Int arithmetic) would fall back to the CPU
		// per call instead.
		seeds, seedInv, err := tree.unitSeeds(stk, top[0], m, natEuclid, func() ([]nat, error) {
			return download(prod(0), 2*L-1)
		})
		if err != nil || len(seeds) == 0 {
			return err
		}
		// p^-1 R = (pR)^-1 R^2 mod m: the inverses in Montgomery form.
		var q, ab nat
		for k, x := range seedInv {
			ab = ab.mulCPU(stk, x, mc.rr)
			q, seedInv[k] = q.div(stk, nil, ab, m)
		}

		// Phase 2: seeds at slots invBase.., the other inverses after them.
		t = time.Now()
		invSlot := make([]int, 2*L-1)
		for i := range invSlot {
			invSlot[i] = -1
		}
		seedHost := make([]uint32, len(seeds)*n)
		for k, v := range seeds {
			invSlot[v] = invBase + k
			putLimbs32(seedHost[k*n:(k+1)*n], seedInv[k])
		}
		next := invBase + len(seeds)
		var down schedule
		for l := len(levels) - 1; l >= 0; l-- {
			a, b, d := a[:0], b[:0], d[:0]
			for _, v := range levels[l] {
				if invSlot[v] < 0 {
					continue
				}
				k := kids[v-L]
				invSlot[k[0]], invSlot[k[1]] = next, next+1
				next += 2
				a = append(a, invSlot[v], invSlot[v])
				b = append(b, prod(k[1]), prod(k[0]))
				d = append(d, invSlot[k[0]], invSlot[k[1]])
			}
			if len(a) > 0 {
				add(&down, a, b, d)
			}
		}
		a, b, d := a[:0], b[:0], d[:0]
		for i := range L {
			if invSlot[i] >= 0 {
				a, b, d = append(a, invSlot[i]), append(b, slotOne), append(d, raw(i))
			}
		}
		add(&down, a, b, d)
		addSince(&dt.pack, t)
		t = time.Now()
		if err := w.copyIn(modView(p, invBase*n, len(seedHost)), seedHost); err != nil {
			return err
		}
		addSince(&dt.copy, t)
		if err := run(&down); err != nil {
			return err
		}
		out, err := download(raw(0), L)
		if err != nil {
			return err
		}
		for i := range L {
			if invSlot[i] >= 0 {
				inv[i] = out[i]
			}
		}
		return nil
	})
	if err != nil {
		return nil, false
	}
	dt.publish()
	return inv, true
}
