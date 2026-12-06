// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

import (
	"fmt"
	"internal/testenv"
	"math/rand"
	"os"
	"slices"
	"testing"
)

// Device tests of the modular batch routes (expBatch, probablyPrimeBatch,
// modInverseBatch). Expected values come from the scalar API; expected
// device counts are the items each route takes, by construction.

// modBits returns the widths in bits from bits that the device routes take
// (expBatchMaxBits is lower on the simulator; see cudaTestMain).
func modBits(bits ...int) []int {
	var w []int
	for _, b := range bits {
		if b <= expBatchMaxBits {
			w = append(w, b)
		}
	}
	return w
}

// modTestModuli returns odd moduli > 1 of at most expBatchMaxBits bits:
// small values, all-ones values, values with only the top and low bits
// set, random values with the top bit set, and values whose top 32-bit
// half word is zero (an odd limb count).
func modTestModuli(r *rand.Rand) []*Int {
	ms := []*Int{NewInt(3), NewInt(5), NewInt(7), NewInt(97), NewInt(1<<32 - 5), NewInt(1<<61 - 1)}
	for _, bits := range modBits(64, 96, 127, 256, 1024, 2048) {
		ones := new(Int).Sub(new(Int).Lsh(intOne, uint(bits)), intOne)
		edge := new(Int).Add(new(Int).Lsh(intOne, uint(bits-1)), intOne)
		rnd := benchBits(r, bits)
		rnd.abs[0] |= 1
		ms = append(ms, ones, edge, rnd)
	}
	return ms
}

// modTestExps returns positive exponents for a modulus of bits bits: 1, 2,
// 3, 65537, 2^64+5 (a zero high half word), all ones, and full-width random
// values of the modulus width and of other limb counts.
func modTestExps(r *rand.Rand, bits int) []*Int {
	ys := []*Int{NewInt(1), NewInt(2), NewInt(3), NewInt(65537), new(Int).Add(new(Int).Lsh(intOne, 64), NewInt(5))}
	ys = append(ys, new(Int).Sub(new(Int).Lsh(intOne, uint(bits)), intOne), benchBits(r, bits), benchBits(r, 33))
	if bits > 64 {
		ys = append(ys, benchBits(r, bits-32))
	}
	return ys
}

// checkExpBatch runs expBatch and requires every result to equal Exp and
// exactly wantDev items to be computed on the device, by the kernel that
// cudaExpMontPow selects.
func checkExpBatch(t *testing.T, name string, x, y, m []*Int, wantDev int) {
	t.Helper()
	cx, cy, cm := cloneInts(x), cloneInts(y), cloneInts(m)
	want := make([]*Int, len(x))
	eligible := 0
	for i := range want {
		want[i] = NewInt(-12345)
		if want[i].Exp(cx[i], cy[i], cm[i]) == nil {
			want[i] = NewInt(-12345) // unchanged
		}
		if expBatchEligible(cx[i], cy[i], cm[i]) {
			eligible++
		}
	}
	if eligible != wantDev {
		t.Fatalf("%s: %d eligible items; the test constructed %d", name, eligible, wantDev)
	}
	z := sentinels(len(x))
	run := func() {
		requirePublished(t, cudaExpRoute, uint64(wantDev), func() {
			expBatch(z, x, y, m)
		})
	}
	if wantDev > 0 {
		requireExpKernel(t, run)
	} else {
		run()
	}
	checkInts(t, name, z, want)
	checkInts(t, name+" bases", x, cx)
	checkInts(t, name+" exponents", y, cy)
	for i := range m {
		if (m[i] == nil) != (cm[i] == nil) || m[i] != nil && m[i].Cmp(cm[i]) != 0 {
			t.Fatalf("%s: modulus %d changed", name, i)
		}
	}
}

// TestCUDAExpBatch requires expBatch to compute every eligible item on the
// device: repeated and varying moduli, mixed limb counts, bases 0, 1, 2,
// m-1 and random, exponents 1, 65537, all ones and full width, batches of
// one, and a batch mixed with ineligible items.
func TestCUDAExpBatch(t *testing.T) {
	requireCUDA(t)
	r := rand.New(rand.NewSource(21))
	var x, y, m []*Int
	for _, mi := range modTestModuli(r) {
		mm1 := new(Int).Sub(mi, intOne)
		for k, yi := range modTestExps(r, mi.BitLen()) {
			for _, xi := range []*Int{new(Int), NewInt(1), NewInt(2), mm1, new(Int).Rand(r, mi)} {
				if mi.BitLen() > 256 && (k+len(x))%3 != 0 {
					continue // keep long full-width jobs few
				}
				x, y, m = append(x, new(Int).Mod(xi, mi)), append(y, yi), append(m, mi)
			}
		}
	}
	checkExpBatch(t, "varying moduli", x, y, m, len(x))

	// A repeated modulus (one *Int, and equal copies).
	bits := modBits(1024, 256)[0]
	m0 := benchBits(r, bits)
	m0.abs[0] |= 1
	x, y, m = nil, nil, nil
	for i := range 40 {
		mi := m0
		if i%2 == 1 {
			mi = new(Int).Set(m0)
		}
		yi := NewInt(65537)
		if i%4 == 3 {
			yi = benchBits(r, bits)
		}
		x, y, m = append(x, new(Int).Rand(r, m0)), append(y, yi), append(m, mi)
	}
	checkExpBatch(t, "repeated modulus", x, y, m, len(x))
	for i := range 3 {
		checkExpBatch(t, fmt.Sprintf("one job %d", i), x[i:i+1], y[i:i+1], m[i:i+1], 1)
	}

	// Ineligible items around eligible ones.
	ex, ey, em := x[:6], y[:6], m[:6]
	odd, even := NewInt(1000003), NewInt(1000004)
	ix := []*Int{NewInt(5), NewInt(5), NewInt(5), NewInt(5), NewInt(5), NewInt(-5), NewInt(1000003), NewInt(2000000), NewInt(3), NewInt(5)}
	iy := []*Int{NewInt(3), NewInt(3), NewInt(3), NewInt(3), NewInt(-1), NewInt(3), NewInt(3), NewInt(3), new(Int), NewInt(7)}
	im := []*Int{nil, new(Int), even, NewInt(-1000003), odd, odd, odd, odd, odd, NewInt(1)}
	var mx, my, mm []*Int
	for i := range ix {
		mx, my, mm = append(mx, ix[i]), append(my, iy[i]), append(mm, im[i])
		if i < len(ex) {
			mx, my, mm = append(mx, ex[i]), append(my, ey[i]), append(mm, em[i])
		}
	}
	checkExpBatch(t, "mixed eligibility", mx, my, mm, len(ex))
}

// TestCUDAExpBatchAlias computes on the device with outputs that are
// inputs of the same and other items.
func TestCUDAExpBatchAlias(t *testing.T) {
	requireCUDA(t)
	m1, m2 := NewInt(1000003), NewInt(998244353)
	a, b, c := NewInt(123457), NewInt(5), NewInt(65537)
	ca, cb, cc, cm1, cm2 := new(Int).Set(a), new(Int).Set(b), new(Int).Set(c), new(Int).Set(m1), new(Int).Set(m2)
	x := []*Int{a, b, c, b}
	y := []*Int{c, c, c, a}
	m := []*Int{m1, m2, m1, m1}
	z := []*Int{m1, b, c, a}
	requirePublished(t, cudaExpRoute, 4, func() { expBatch(z, x, y, m) })
	want := []*Int{
		new(Int).Exp(ca, cc, cm1), new(Int).Exp(cb, cc, cm2), new(Int).Exp(cc, cc, cm1), new(Int).Exp(cb, ca, cm1),
	}
	checkInts(t, "expBatch alias", z, want)
}

// requireExpKernel fails t unless, while f ran, expBatch's device route
// completed launches of the kernel that cudaExpMontPow selects and none
// of the other one.
func requireExpKernel(t *testing.T, f func()) {
	t.Helper()
	sel, other := "montexp", "montpow"
	if cudaExpMontPow {
		sel, other = other, sel
	}
	ns, no := cudaKernelLaunchCount(sel), cudaKernelLaunchCount(other)
	s0, o0 := ns.Load(), no.Load()
	f()
	if s, o := ns.Load()-s0, no.Load()-o0; s == 0 || o != 0 {
		t.Fatalf("expBatch completed %d %s launches and %d %s launches; want only %s", s, sel, o, other, sel)
	}
	t.Logf("expBatch ran %s", sel)
}

// TestCUDAExpKernel checks that GGC_CUDA_EXP_KERNEL selects the kernel of
// expBatch's device route, and (in checkExpBatch, as for every expBatch
// device test) that the selected kernel is the one that computes: a run
// meant for montpow cannot pass on montexp.
func TestCUDAExpKernel(t *testing.T) {
	if want := os.Getenv("GGC_CUDA_EXP_KERNEL") == "montpow"; cudaExpMontPow != want {
		t.Fatalf("cudaExpMontPow = %v with GGC_CUDA_EXP_KERNEL=%q", cudaExpMontPow, os.Getenv("GGC_CUDA_EXP_KERNEL"))
	}
	requireCUDA(t)
	r := rand.New(rand.NewSource(31))
	var x, y, m []*Int
	for _, bits := range modBits(32, 96, 256) {
		mi := benchBits(r, bits)
		mi.abs[0] |= 1
		x, y, m = append(x, new(Int).Rand(r, mi)), append(y, benchBits(r, bits)), append(m, mi)
	}
	checkExpBatch(t, "selected kernel", x, y, m, len(x))
}

// TestCUDAExpBatchKernels runs both kernels of expBatch's device route,
// whatever the run selected: every modulus, exponent and base kind of
// TestCUDAExpBatch in one batch of mixed limb counts, a group of 37 jobs
// (a partial second warp), and batches split into several launches, with
// a montpow stride of 32 and of the job count.
func TestCUDAExpBatchKernels(t *testing.T) {
	requireCUDA(t)
	r := rand.New(rand.NewSource(33))
	var x, y, m []*Int
	for _, mi := range modTestModuli(r) {
		mm1 := new(Int).Sub(mi, intOne)
		for k, yi := range modTestExps(r, mi.BitLen()) {
			for _, xi := range []*Int{new(Int), NewInt(1), mm1, new(Int).Rand(r, mi)} {
				if mi.BitLen() > 64 && (k+len(x))%4 != 0 {
					continue // keep long jobs few
				}
				x, y, m = append(x, new(Int).Mod(xi, mi)), append(y, yi), append(m, mi)
			}
		}
	}
	for range 37 {
		mi := benchBits(r, 96)
		mi.abs[0] |= 1
		x, y, m = append(x, new(Int).Rand(r, mi)), append(y, benchBits(r, 64)), append(m, mi)
	}
	// 256-bit moduli and exponents: 185 montpow words per job.
	var px, py, pm []*Int
	for range 70 {
		mi := benchBits(r, 256)
		mi.abs[0] |= 1
		px, py, pm = append(px, new(Int).Rand(r, mi)), append(py, benchBits(r, 256)), append(pm, mi)
	}
	pass := cudaPassWords
	defer func(v bool) { cudaExpMontPow, cudaPassWords = v, pass }(cudaExpMontPow)
	for _, pow := range []bool{false, true} {
		cudaExpMontPow = pow
		checkExpBatch(t, "mixed", x, y, m, len(x))
		checkExpBatch(t, "one job", x[:1], y[:1], m[:1], 1)
		for _, words := range []int{40 * 185, 4096} {
			cudaPassWords = words
			checkExpBatch(t, fmt.Sprintf("passes of %d words", words), px, py, pm, len(px))
		}
		cudaPassWords = pass
	}
}

// TestCUDAProbablyPrimeBatch requires the Miller-Rabin stage of every
// candidate that survives the filters to run on the device, for 0, 1, 5
// and 20 rounds (plus the forced base 2): primes, composites, Carmichael
// numbers, strong pseudoprimes, extra strong Lucas pseudoprimes, and
// composites that only the filters reject.
func TestCUDAProbablyPrimeBatch(t *testing.T) {
	requireCUDA(t)
	all := batchPrimeTestInputs()
	// Survivors of the filters with more limbs.
	r := rand.New(rand.NewSource(23))
	for _, bits := range []int{128, 256 - 17, 512, 1024} {
		var p *Int
		for p == nil || !p.ProbablyPrime(10) {
			p = benchBits(r, bits)
			p.abs[0] |= 1
		}
		all = append(all, p, new(Int).Mul(p, NewInt(65537)))
	}
	var x []*Int
	survivors := 0
	for _, v := range all {
		if v.BitLen() > expBatchMaxBits {
			continue
		}
		x = append(x, v)
		if _, done := v.probablyPrimeFilter(); !done {
			survivors++
		}
	}
	// Both variants of the device stage: screening with the first base,
	// and all pairs in one launch.
	defer func(v bool) { cudaMillerRabinScreen = v }(cudaMillerRabinScreen)
	for _, screen := range []bool{true, false} {
		cudaMillerRabinScreen = screen
		t.Run(fmt.Sprintf("screen=%v", screen), func(t *testing.T) {
			cx := cloneInts(x)
			for _, n := range []int{0, 1, 5, 20} {
				var got []bool
				requirePublished(t, cudaMillerRabinRoute, uint64(survivors), func() { got = probablyPrimeBatch(x, n) })
				for i := range x {
					if want := cx[i].ProbablyPrime(n); got[i] != want {
						t.Errorf("n=%d: probablyPrimeBatch(%v) = %v; want %v", n, cx[i], got[i], want)
					}
				}
				checkInts(t, "probablyPrimeBatch inputs", x, cx)
			}
			// One candidate, and a batch the filters decide alone.
			p := NewInt(1000003)
			requirePublished(t, cudaMillerRabinRoute, 1, func() {
				if got := probablyPrimeBatch([]*Int{p}, 3); !got[0] {
					t.Errorf("probablyPrimeBatch(%v) = false", p)
				}
			})
			requirePublished(t, cudaMillerRabinRoute, 0, func() {
				if got := probablyPrimeBatch([]*Int{NewInt(-7), NewInt(4), NewInt(7), NewInt(15)}, 3); !slices.Equal(got, []bool{false, false, true, false}) {
					t.Errorf("probablyPrimeBatch(filtered) = %v", got)
				}
			})
		})
	}
}

// TestCUDAMillerRabinStage runs the device stage on jobs whose verdicts
// are decided by the first base, by a later base (so by the second launch
// when screening), or by no base, in both variants.
func TestCUDAMillerRabinStage(t *testing.T) {
	requireCUDA(t)
	job := func(n string, bases ...int64) millerRabinJob {
		v, _ := new(Int).SetString(n, 10)
		j := millerRabinJob{millerRabin: v.abs.millerRabinSetup()}
		for _, b := range bases {
			j.bases = append(j.bases, nat(nil).setUint64(uint64(b)))
		}
		return j
	}
	jobs := []millerRabinJob{
		job("2047", 2, 3), // a strong pseudoprime to base 2 only
		job("2047", 3, 2),
		job("3215031751", 2, 3, 5, 7), // a strong pseudoprime to bases 2, 3, 5, 7
		job("3215031751", 2, 3, 5, 7, 11),
		job("561", 2),
		job("1000003", 2),
		job("1000003", 5, 7, 2),
		job("18446744073709551557", 3, 1000003, 2), // 2^64-59, prime
		job("3317044064679887385961981", 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41),
	}
	stk := getStack()
	defer stk.free()
	want := make([]bool, len(jobs))
	for j := range jobs {
		want[j] = jobs[j].rounds(stk)
	}
	if !slices.Contains(want, true) || !slices.Contains(want, false) {
		t.Fatalf("want = %v; want a mix", want)
	}
	defer func(v bool) { cudaMillerRabinScreen = v }(cudaMillerRabinScreen)
	for _, screen := range []bool{true, false} {
		cudaMillerRabinScreen = screen
		if got, ok := millerRabinStageDevice(jobs); !ok || !slices.Equal(got, want) {
			t.Errorf("screen=%v: millerRabinStageDevice = %v, %v; want %v", screen, got, ok, want)
		}
	}
}

// modInverseDeviceCount returns the number of items of g that the device
// route of modInverseBatch inverts: those with an inverse, for an odd
// modulus with |n| > 1 that the routes take.
func modInverseDeviceCount(g []*Int, n *Int) int {
	an := new(Int).Abs(n)
	if an.Bit(0) == 0 || an.Cmp(intOne) <= 0 || an.BitLen() > expBatchMaxBits {
		return 0
	}
	c := 0
	for _, gi := range g {
		if new(Int).ModInverse(gi, n) != nil {
			c++
		}
	}
	return c
}

func checkModInverseBatch(t *testing.T, name string, g []*Int, n *Int) {
	t.Helper()
	cg, cn := cloneInts(g), new(Int).Set(n)
	want := make([]*Int, len(g))
	wantOK := make([]bool, len(g))
	for i := range g {
		want[i] = NewInt(-12345)
		wantOK[i] = want[i].ModInverse(cg[i], cn) != nil
	}
	z := sentinels(len(g))
	var ok []bool
	requirePublished(t, cudaModInverseRoute, uint64(modInverseDeviceCount(cg, cn)), func() {
		ok = modInverseBatch(z, g, n)
	})
	if !slices.Equal(ok, wantOK) {
		t.Errorf("%s: ok = %v; want %v", name, ok, wantOK)
	}
	checkInts(t, name, z, want)
	checkInts(t, name+" inputs", g, cg)
	checkInts(t, name+" modulus", []*Int{n}, []*Int{cn})
}

// TestCUDAModInverseBatch requires modInverseBatch to invert on the device
// every item that has an inverse modulo an odd modulus, including when
// zeros and non-units force the failure isolation: prime, prime power and
// composite moduli, all units, all non-units, negative and unreduced
// inputs, and trees of many shapes.
func TestCUDAModInverseBatch(t *testing.T) {
	requireCUDA(t)
	r := rand.New(rand.NewSource(25))
	var tested int
	for _, c := range modInverseCases(r) {
		an := new(Int).Abs(c.n)
		if an.Bit(0) == 0 || an.Cmp(intOne) <= 0 || an.BitLen() > expBatchMaxBits {
			continue
		}
		for _, k := range []int{1, 2, 3, 5, 8, 33, len(c.g)} {
			g := c.g[:min(k, len(c.g))]
			checkModInverseBatch(t, fmt.Sprintf("%s k=%d", c.name, len(g)), g, c.n)
			tested++
		}
	}
	if tested == 0 {
		t.Fatal("no odd modulus")
	}
	// A larger tree with sparse non-units under a composite modulus, as in
	// BenchmarkModInverseBatch.
	f := NewInt(65521)
	n := new(Int).Mul(f, NewInt(1000003*999983))
	g := make([]*Int, 300)
	for i := range g {
		switch {
		case i%37 == 5:
			g[i] = new(Int).Mul(f, NewInt(int64(i)))
		case i%53 == 7:
			g[i] = new(Int)
		default:
			g[i] = NewInt(int64(i*i + 1))
		}
	}
	checkModInverseBatch(t, "sparse non-units", g, n)

	// Random mixes of units, zeros and non-units for every tree size up
	// to 40, so that the isolation meets every tree shape.
	n = NewInt(3 * 5 * 7 * 1000003)
	for size := 1; size <= 40; size++ {
		g := make([]*Int, size)
		for i := range g {
			switch r.Intn(8) {
			case 0:
				g[i] = NewInt(int64(5 * r.Intn(10000)))
			case 1:
				g[i] = NewInt(int64(-1000003 * r.Intn(100)))
			case 2:
				g[i] = new(Int)
			default:
				g[i] = NewInt(r.Int63n(3*n.Int64()) - n.Int64())
			}
		}
		checkModInverseBatch(t, fmt.Sprintf("random size=%d", size), g, n)
	}
}

// TestCUDAModBatchPasses lowers the device memory budget of one pass, so
// that expBatch and probablyPrimeBatch run in several launches and passes
// (reusing buffers), and an inversion tree that does not fit stays on the
// CPU.
func TestCUDAModBatchPasses(t *testing.T) {
	requireCUDA(t)
	defer func(w int) { cudaPassWords = w }(cudaPassWords)
	cudaPassWords = 4096
	r := rand.New(rand.NewSource(29))
	// 256-bit moduli and exponents: 82 words per job, 49 jobs per launch.
	var x, y, m []*Int
	for range 2*49 + 3 {
		mi := benchBits(r, 256)
		mi.abs[0] |= 1
		x, y, m = append(x, new(Int).Rand(r, mi)), append(y, benchBits(r, 256)), append(m, mi)
	}
	checkExpBatch(t, "expBatch passes", x, y, m, len(x))

	var p []*Int
	survivors := 0
	for _, v := range batchPrimeTestInputs() {
		if v.BitLen() <= 128 {
			p = append(p, v)
			if _, done := v.probablyPrimeFilter(); !done {
				survivors++
			}
		}
	}
	cp := cloneInts(p)
	defer func(v bool) { cudaMillerRabinScreen = v }(cudaMillerRabinScreen)
	for _, screen := range []bool{true, false} {
		cudaMillerRabinScreen = screen
		var got []bool
		requirePublished(t, cudaMillerRabinRoute, uint64(survivors), func() { got = probablyPrimeBatch(p, 20) })
		for i := range p {
			if want := cp[i].ProbablyPrime(20); got[i] != want {
				t.Errorf("screen=%v: probablyPrimeBatch(%v) = %v; want %v", screen, cp[i], got[i], want)
			}
		}
	}

	n := NewInt(1000003)
	g := make([]*Int, 400)
	for i := range g {
		g[i] = NewInt(int64(i + 1))
	}
	cg := cloneInts(g)
	z := sentinels(len(g))
	requirePublished(t, cudaModInverseRoute, 0, func() { modInverseBatch(z, g, n) })
	for i := range g {
		if want := new(Int).ModInverse(cg[i], n); z[i].Cmp(want) != 0 {
			t.Fatalf("modInverseBatch item %d = %v; want %v", i, z[i], want)
		}
	}
}

// TestCUDAModInverseBatchAlias inverts on the device with outputs that are
// inputs, the modulus, and shared.
func TestCUDAModInverseBatchAlias(t *testing.T) {
	requireCUDA(t)
	n := NewInt(3 * 1000003)
	a, b, c, d := NewInt(10), NewInt(-7), NewInt(6), NewInt(5)
	ca, cb, cd, cn := new(Int).Set(a), new(Int).Set(b), new(Int).Set(d), new(Int).Set(n)
	e := NewInt(1)
	g := []*Int{a, b, c, d, a, a}
	z := []*Int{a, d, NewInt(42), n, e, e}
	var ok []bool
	requirePublished(t, cudaModInverseRoute, 5, func() { ok = modInverseBatch(z, g, n) })
	inv := func(x *Int) *Int { return new(Int).ModInverse(x, cn) }
	if !slices.Equal(ok, []bool{true, true, false, true, true, true}) {
		t.Errorf("ok = %v", ok)
	}
	checkInts(t, "modInverseBatch alias", z, []*Int{inv(ca), inv(cb), NewInt(42), inv(cd), inv(ca), inv(ca)})
}

// TestCUDAModBatchIneligible checks batches that the device routes do not
// take: they compute on the CPU and publish nothing. It needs no device.
func TestCUDAModBatchIneligible(t *testing.T) {
	x := []*Int{NewInt(3), NewInt(-3), NewInt(10), NewInt(3), NewInt(3), NewInt(3)}
	y := []*Int{NewInt(5), NewInt(5), NewInt(5), new(Int), NewInt(-1), NewInt(5)}
	m := []*Int{NewInt(8), NewInt(7), NewInt(7), NewInt(7), NewInt(7), nil}
	checkExpBatch(t, "ineligible expBatch", x, y, m, 0)
	requirePublished(t, cudaMillerRabinRoute, 0, func() {
		if got := probablyPrimeBatch([]*Int{NewInt(2), NewInt(9), NewInt(-11), new(Int)}, 2); !slices.Equal(got, []bool{true, false, false, false}) {
			t.Errorf("probablyPrimeBatch = %v", got)
		}
	})
	g := []*Int{NewInt(3), NewInt(-4), new(Int), NewInt(1)}
	for _, n := range []*Int{NewInt(16), NewInt(30), NewInt(1), NewInt(-1)} {
		checkModInverseBatch(t, "modulus "+n.String(), g, n)
	}
	checkModInverseBatch(t, "modulus 0", []*Int{NewInt(1), NewInt(3)}, new(Int))
	checkModInverseBatch(t, "only zeros", []*Int{new(Int), NewInt(7)}, NewInt(7))
}

// TestCUDAModBatchUnavailable runs the modular batch entries with no
// visible device, in a child process: the CPU computes every item, the
// inputs stay intact, and nothing is published.
func TestCUDAModBatchUnavailable(t *testing.T) {
	const child = "GGC_TEST_CUDA_UNAVAILABLE"
	if os.Getenv(child) != "1" {
		exe, err := os.Executable()
		if err != nil {
			t.Fatal(err)
		}
		cmd := testenv.Command(t, exe, "-test.run=^TestCUDAModBatchUnavailable$", "-test.v")
		cmd.Env = append(cmd.Environ(), child+"=1", "CUDA_VISIBLE_DEVICES=", "GGC_CUDA_WARM=")
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("CUDA-disabled child: %v\n%s", err, out)
		}
		return
	}
	if !cudaBatchEnabled {
		t.Skip("GGC_CUDA_ROUTES=0")
	}
	r := rand.New(rand.NewSource(27))
	m := benchBits(r, 256)
	m.abs[0] |= 1
	x := []*Int{new(Int).Rand(r, m), NewInt(2), new(Int).Sub(m, intOne)}
	y := []*Int{NewInt(65537), benchBits(r, 256), NewInt(1)}
	ms := []*Int{m, m, m}
	if expBatchDevice(make([]Int, 3), []int{0, 1, 2}, x, y, ms) {
		t.Fatal("expBatchDevice succeeded with CUDA_VISIBLE_DEVICES empty")
	}
	requirePublished(t, cudaExpRoute, 0, func() {
		cx, cy := cloneInts(x), cloneInts(y)
		z := []*Int{x[0], new(Int), y[2]} // outputs alias inputs
		expBatch(z, x, y, ms)
		for i := range z {
			if want := new(Int).Exp(cx[i], cy[i], m); z[i].Cmp(want) != 0 {
				t.Errorf("fallback expBatch item %d = %v; want %v", i, z[i], want)
			}
		}
		checkInts(t, "fallback expBatch exponents", y[:2], cy[:2])
	})
	in := batchPrimeTestInputs()
	cin := cloneInts(in)
	requirePublished(t, cudaMillerRabinRoute, 0, func() {
		got := probablyPrimeBatch(in, 2)
		for i := range in {
			if want := cin[i].ProbablyPrime(2); got[i] != want {
				t.Errorf("fallback probablyPrimeBatch(%v) = %v; want %v", cin[i], got[i], want)
			}
		}
	})
	checkInts(t, "fallback probablyPrimeBatch inputs", in, cin)
	g := []*Int{NewInt(10), NewInt(-7), NewInt(6), new(Int), NewInt(5)}
	n := NewInt(3 * 1000003)
	if _, ok := modInverseTreeDevice([]nat{natOne, natTwo}, n.abs); ok {
		t.Fatal("modInverseTreeDevice succeeded with CUDA_VISIBLE_DEVICES empty")
	}
	cg := cloneInts(g)
	z := sentinels(len(g))
	requirePublished(t, cudaModInverseRoute, 0, func() { modInverseBatch(z, g, n) })
	for i := range g {
		want := NewInt(-12345)
		if want.ModInverse(cg[i], n) == nil {
			want = NewInt(-12345)
		}
		if z[i].Cmp(want) != 0 {
			t.Errorf("fallback modInverseBatch item %d = %v; want %v", i, z[i], want)
		}
	}
	checkInts(t, "fallback modInverseBatch inputs", g, cg)
}
