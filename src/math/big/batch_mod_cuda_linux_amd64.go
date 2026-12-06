// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

// Device stages of the modular batch entries, with the kernels generated
// from _gen/kernels (see the contracts in their _test.go files):
//
//	expBatch            montexp: one whole exponentiation per thread
//	                    (montpow instead, if cudaExpMontPow is set)
//	probablyPrimeBatch  millerrabin: one Miller-Rabin round per thread
//	modInverseBatch     montmul: a product tree resident in device memory
//
// Each stage uses one device session per batch (cudaRun), computes the
// Montgomery constants of each distinct modulus once on the CPU, checks the
// kernel bounds before launching, and stages its results until the whole
// device stage has succeeded. On any error the entry computes on the CPU,
// with its inputs untouched. Public data only: nothing here is constant
// time.

import (
	_ "embed"
	"time"
)

//go:embed montmul.ptx
var montMulPTX string

//go:embed montexp.ptx
var montExpPTX string

//go:embed millerrabin.ptx
var millerRabinPTX string

//go:embed montpow.ptx
var montPowPTX string

// cudaExpMontPow makes expBatchDevice run the montpow kernel instead of
// montexp. It is off: montpow is a prototype, unmeasured on hardware and
// without an arithmetic proof (see Proofs/README.md). The cuda test
// binary sets it with GGC_CUDA_EXP_KERNEL=montpow.
var cudaExpMontPow = false

// The routes count the device results the entries published: items of
// expBatch and modInverseBatch, and Miller-Rabin jobs (candidates) of
// probablyPrimeBatch whose device verdicts were used.
var (
	cudaExpRoute         = &cudaRoute{name: "expBatch"}
	cudaMillerRabinRoute = &cudaRoute{name: "probablyPrimeBatch Miller-Rabin"}
	cudaModInverseRoute  = &cudaRoute{name: "modInverseBatch"}
)

func expBatch(z, x, y, m []*Int) []bool {
	var dev func([]Int, []int) bool
	published := 0
	if cudaBatchEnabled {
		dev = func(t []Int, idx []int) bool {
			if !expBatchDevice(t, idx, x, y, m) {
				return false
			}
			published = len(idx)
			return true
		}
	}
	ok := expBatchStaged(z, x, y, m, dev)
	// expBatchStaged has committed the device results.
	cudaExpRoute.published.Add(uint64(published))
	return ok
}

// expBatchDevice sets t[i] = x[i]**y[i] mod m[i] for the eligible items
// listed in idx (see expBatchEligible), with one montexp thread per item.
//
// Items are grouped by the 32-bit limb counts (n, e) of the modulus and the
// exponent, one launch per group: the kernel takes n and e per launch and
// pays for every limb, so padding would cost O(n^2) per Montgomery step
// for a shorter modulus and 32 squarings per leading zero exponent limb,
// while a group costs only a launch (split only beyond cudaPassWords
// device words). Record of job j (rl = 3n+e+1 words):
// m, R^2 mod m, x, y (e limbs), m' = -m^-1 mod 2^32, with R = 2^(32n);
// output n limbs; scratch 5n+1 words.
//
// With cudaExpMontPow the same groups run the montpow kernel
// (montPowLaunches).
func expBatchDevice(t []Int, idx []int, x, y, m []*Int) bool {
	if cudaDriverMissing() {
		return false
	}
	start := time.Now()
	stk := getStack()
	defer stk.free()
	mods := cudaMontCache{stk: stk}
	type group struct {
		n, e  int
		items []int
		mods  []*cudaMont
	}
	var groups []*group
	shapes := make(map[[2]int]*group)
	for _, i := range idx {
		mc := mods.get(m[i].abs)
		e := limbs32Len(y[i].abs)
		g := shapes[[2]int{mc.n, e}]
		if g == nil {
			g = &group{n: mc.n, e: e}
			shapes[[2]int{mc.n, e}] = g
			groups = append(groups, g)
		}
		g.items = append(g.items, i)
		g.mods = append(g.mods, mc)
	}

	pow := cudaExpMontPow
	var ls []*cudaJobLaunch
	for _, g := range groups {
		if pow {
			l := montPowLaunches(t, x, y, g.n, g.e, g.items, g.mods)
			if l == nil {
				return false
			}
			ls = append(ls, l...)
			continue
		}
		n, e := g.n, g.e
		rl, sl := 3*n+e+1, 5*n+1
		// The kernel performs 64e+3 Montgomery steps; its indices reach
		// jobs*rl, jobs*sl and jobs*n, below cudaPassWords < 2^32.
		if checkU32("montexp", n, e, 64*e+3) != nil {
			return false
		}
		step := max(1, cudaPassWords/(rl+sl+n))
		for lo := 0; lo < len(g.items); lo += step {
			hi := min(lo+step, len(g.items))
			items, ms := g.items[lo:hi], g.mods[lo:hi]
			jobs := len(items)
			ls = append(ls, &cudaJobLaunch{
				jobs:    jobs,
				words:   []int{jobs * n, jobs * rl, jobs * sl}, // z, c, s
				scalars: []uint32{uint32(n), uint32(e), uint32(jobs)},
				out:     0,
				pack: func() ([][]uint32, error) {
					c := make([]uint32, jobs*rl)
					for j, i := range items {
						r, mc := c[j*rl:(j+1)*rl], ms[j]
						putLimbs32(r[:n], mc.m)
						putLimbs32(r[n:2*n], mc.rr)
						putLimbs32(r[2*n:3*n], x[i].abs)
						putLimbs32(r[3*n:3*n+e], y[i].abs)
						r[3*n+e] = mc.mp
					}
					return [][]uint32{nil, c, nil}, nil
				},
				unpack: func(z []uint32) error {
					nw := (n + 1) / 2
					buf := make(nat, jobs*nw)
					for j, i := range items {
						v := natFromLimbs32(buf[j*nw:(j+1)*nw:(j+1)*nw], z[j*n:(j+1)*n])
						if v.cmp(ms[j].m) >= 0 {
							return errCUDAResult
						}
						t[i].neg, t[i].abs = false, v
					}
					return nil
				},
			})
		}
	}
	var dt cudaStageTime
	addSince(&dt.pack, start)
	image, entry := montExpPTX, "montexp"
	if pow {
		image, entry = montPowPTX, "montpow"
	}
	if err := cudaRun(func(w *cudaWorker) error {
		return cudaRunPasses(w, &dt, image, entry, ls)
	}); err != nil {
		return false
	}
	dt.publish()
	return true
}

// montPowLaunches returns the montpow launches of one (n, e) group of
// expBatchDevice, or nil if a kernel bound does not hold.
//
// The kernel's buffers are interleaved by job: word w of job j is cell
// w*stride + j, so that the threads of a warp access consecutive cells.
// Words per job: the record of montexp (rl = 3n+e+1; the modulus and its
// constants are stored per job, also when jobs share a modulus), output
// n, scratch 18n. A launch has whole warps of jobs when cudaPassWords
// allows 32 jobs, and then its stride is the job count rounded up to a
// multiple of 32, so that every row of a warp starts at a multiple of 32
// cells; otherwise the stride is the job count.
func montPowLaunches(t []Int, x, y []*Int, n, e int, items []int, mods []*cudaMont) []*cudaJobLaunch {
	rl, sl := 3*n+e+1, 18*n
	step := max(1, cudaPassWords/(rl+sl+n))
	if step >= 32 {
		step &^= 31
	}
	var ls []*cudaJobLaunch
	for lo := 0; lo < len(items); lo += step {
		hi := min(lo+step, len(items))
		items, ms := items[lo:hi], mods[lo:hi]
		jobs := len(items)
		stride := (jobs + 31) &^ 31
		if stride > step {
			stride = jobs
		}
		// The kernel performs 40e+13 Montgomery steps; its indices stay
		// below (sl+1)*stride and rl*stride.
		if checkU32("montpow", n, e, 40*e+13, (sl+1)*stride, rl*stride) != nil {
			return nil
		}
		// A buffer of k words per job ends with job jobs-1's last word.
		size := func(k int) int { return (k-1)*stride + jobs }
		ls = append(ls, &cudaJobLaunch{
			jobs:    jobs,
			words:   []int{size(n), size(rl), size(sl)}, // z, c, s
			scalars: []uint32{uint32(n), uint32(e), uint32(jobs), uint32(stride)},
			out:     0,
			pack: func() ([][]uint32, error) {
				c := make([]uint32, size(rl))
				for j, i := range items {
					mc := ms[j]
					putLimbs32Lane(c, stride, j, 0, mc.m)
					putLimbs32Lane(c, stride, j, n, mc.rr)
					putLimbs32Lane(c, stride, j, 2*n, x[i].abs)
					putLimbs32Lane(c, stride, j, 3*n, y[i].abs)
					c[(3*n+e)*stride+j] = mc.mp
				}
				return [][]uint32{nil, c, nil}, nil
			},
			unpack: func(z []uint32) error {
				nw := (n + 1) / 2
				buf := make(nat, jobs*nw)
				limbs := make([]uint32, n)
				for j, i := range items {
					for w := range limbs {
						limbs[w] = z[w*stride+j]
					}
					v := natFromLimbs32(buf[j*nw:(j+1)*nw:(j+1)*nw], limbs)
					if v.cmp(ms[j].m) >= 0 {
						return errCUDAResult
					}
					t[i].neg, t[i].abs = false, v
				}
				return nil
			},
		})
	}
	return ls
}

func probablyPrimeBatch(x []*Int, n int) []bool {
	if !cudaBatchEnabled {
		return probablyPrimeBatchStages(x, n, millerRabinStageCPU)
	}
	published := 0
	res := probablyPrimeBatchStages(x, n, func(jobs []millerRabinJob) []bool {
		pass := make([]bool, len(jobs))
		var dev []millerRabinJob
		var di, cpu []int
		for j := range jobs {
			if jobs[j].n.bitLen() <= expBatchMaxBits {
				dev, di = append(dev, jobs[j]), append(di, j)
			} else {
				cpu = append(cpu, j)
			}
		}
		if len(dev) > 0 {
			if dp, ok := millerRabinStageDevice(dev); ok {
				for k, j := range di {
					pass[j] = dp[k]
				}
				published = len(dev)
			} else {
				cpu = append(cpu, di...)
			}
		}
		stk := getStack()
		defer stk.free()
		for _, j := range cpu {
			pass[j] = jobs[j].rounds(stk)
		}
		return pass
	})
	// probablyPrimeBatchStages has used the device verdicts.
	cudaMillerRabinRoute.published.Add(uint64(published))
	return res
}

// cudaMillerRabinScreen selects the screening variant of
// millerRabinStageDevice (the default); false selects one launch of all
// pairs.
var cudaMillerRabinScreen = true

// millerRabinStageDevice runs the Miller-Rabin rounds of every job on the
// device and reports per job whether all its rounds pass, with one
// millerrabin thread per (candidate, base) pair and no host round trip
// per squaring.
//
// With cudaMillerRabinScreen, a first launch runs only each job's first
// base, and a second one the remaining bases of the jobs that passed it.
// A job passes exactly when all its rounds pass, so any base may screen;
// the first one is the round that ProbablyPrime runs first, so the device
// rejects in the first launch exactly the candidates that the CPU rejects
// after one round (most composites that survive the filters), and the
// second launch has the CPU's remaining work. For n = 0 the only base is
// the forced base 2, and there is no second launch. The price is one more
// host round trip (verdicts down, pairs and records of the survivors up).
// Without it, all pairs run in one launch.
//
// Launches are per limb count n (and split beyond cudaPassWords device
// words). Candidate record (rl = 4n+2 words): N, R^2 mod N, R mod N, q (n
// limbs), m' = -N^-1 mod 2^32, k, where N-1 = q<<k and R = 2^(32n). Pair
// record (n+1 words): the candidate's number within its launch, then the
// base. The bases are the job's own, in order (the forced base 2 last).
// The candidates are odd and at least 64 (probablyPrimeFilter), so k >= 1,
// and the bases lie in [2, N-2].
func millerRabinStageDevice(jobs []millerRabinJob) ([]bool, bool) {
	if cudaDriverMissing() {
		return nil, false
	}
	start := time.Now()
	stk := getStack()
	defer stk.free()
	mods := cudaMontCache{stk: stk, withRm: true}
	mcs := make([]*cudaMont, len(jobs))
	all := make([]int, len(jobs))
	pass := make([]bool, len(jobs))
	for j := range jobs {
		job := &jobs[j]
		mcs[j], all[j], pass[j] = mods.get(job.n), j, true
		// The kernel performs 64n+k steps.
		if checkU32("millerrabin", int(job.k), 64*mcs[j].n+int(job.k)) != nil {
			return nil, false
		}
		for _, base := range job.bases {
			if base.cmp(job.n) >= 0 {
				return nil, false
			}
		}
	}
	var dt cudaStageTime
	addSince(&dt.pack, start)
	// run runs bases [from, to) (to < 0: all) of the jobs sel.
	run := func(w *cudaWorker, sel []int, from, to int) error {
		t := time.Now()
		ls := millerRabinLaunches(jobs, mcs, pass, sel, from, to)
		addSince(&dt.pack, t)
		return cudaRunPasses(w, &dt, millerRabinPTX, "millerrabin", ls)
	}
	if err := cudaRun(func(w *cudaWorker) error {
		if !cudaMillerRabinScreen {
			return run(w, all, 0, -1)
		}
		if err := run(w, all, 0, 1); err != nil {
			return err
		}
		var rest []int
		for j := range jobs {
			if pass[j] && len(jobs[j].bases) > 1 {
				rest = append(rest, j)
			}
		}
		if len(rest) == 0 {
			return nil
		}
		return run(w, rest, 1, -1)
	}); err != nil {
		return nil, false
	}
	dt.publish()
	return pass, true
}

// millerRabinLaunches returns the millerrabin launches for bases [from, to)
// (to < 0: all) of the jobs sel, grouped by limb count. Their unpacking
// clears pass[j] when a round of job j fails.
func millerRabinLaunches(jobs []millerRabinJob, mcs []*cudaMont, pass []bool, sel []int, from, to int) []*cudaJobLaunch {
	bases := func(j int) []nat {
		b := jobs[j].bases
		if to >= 0 && to < len(b) {
			b = b[:to]
		}
		return b[min(from, len(b)):]
	}
	var order []int
	groups := make(map[int][]int)
	for _, j := range sel {
		if len(bases(j)) == 0 {
			continue
		}
		n := mcs[j].n
		if groups[n] == nil {
			order = append(order, n)
		}
		groups[n] = append(groups[n], j)
	}
	var ls []*cudaJobLaunch
	for _, n := range order {
		g := groups[n]
		rl, pl, sl := 4*n+2, n+1, 5*n+1
		for lo := 0; lo < len(g); {
			// Whole candidates per launch, within cudaPassWords.
			hi, pairs, words := lo, 0, 0
			for hi < len(g) {
				b := len(bases(g[hi]))
				if w := rl + b*(1+pl+sl); hi == lo || words+w <= cudaPassWords {
					hi, pairs, words = hi+1, pairs+b, words+w
					continue
				}
				break
			}
			cands := g[lo:hi]
			lo = hi
			ls = append(ls, &cudaJobLaunch{
				jobs:    pairs,
				words:   []int{pairs, pairs * pl, len(cands) * rl, pairs * sl}, // v, p, c, s
				scalars: []uint32{uint32(n), uint32(pairs)},
				out:     0,
				pack: func() ([][]uint32, error) {
					c := make([]uint32, len(cands)*rl)
					p := make([]uint32, pairs*pl)
					t := 0
					for ci, j := range cands {
						job, mc := &jobs[j], mcs[j]
						r := c[ci*rl : (ci+1)*rl]
						putLimbs32(r[:n], mc.m)
						putLimbs32(r[n:2*n], mc.rr)
						putLimbs32(r[2*n:3*n], mc.rm)
						putLimbs32(r[3*n:4*n], job.q)
						r[4*n], r[4*n+1] = mc.mp, uint32(job.k)
						for _, base := range bases(j) {
							p[t*pl] = uint32(ci)
							putLimbs32(p[t*pl+1:(t+1)*pl], base)
							t++
						}
					}
					return [][]uint32{nil, p, c, nil}, nil
				},
				unpack: func(v []uint32) error {
					t := 0
					for _, j := range cands {
						for range bases(j) {
							if v[t] > 1 {
								return errCUDAResult
							}
							pass[j] = pass[j] && v[t] == 1
							t++
						}
					}
					return nil
				},
			})
		}
	}
	return ls
}

func modInverseBatch(z, g []*Int, n *Int) []bool {
	if !cudaBatchEnabled {
		return modInverseBatchCPU(z, g, n)
	}
	published := 0
	ok := modInverseBatchLeaves(z, g, n, func(leaves []nat, m nat) []nat {
		if inv, ok := modInverseTreeDevice(leaves, m); ok {
			for _, v := range inv {
				if v != nil {
					published++
				}
			}
			return inv
		}
		return modInverseTree(leaves, m, modMulBatchCPU)
	})
	// modInverseBatchLeaves has committed the device inverses.
	cudaModInverseRoute.published.Add(uint64(published))
	return ok
}
