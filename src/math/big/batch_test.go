// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package big

import (
	"fmt"
	"math/rand"
	"slices"
	"strings"
	"sync"
	"testing"
)

// Differential tests of the build-selected batch entries (and of the
// scalar mul/sqr route) against independent scalar API calls.

// batchNat returns an n-word nat: random with the top bit set (kind 0),
// all ones (kind 1), or 2^(n*_W-1) + 1 (kind 2).
func batchNat(r *rand.Rand, n, kind int) nat {
	x := make(nat, n)
	for i := range x {
		switch kind {
		case 0:
			x[i] = Word(r.Uint64())
		case 1:
			x[i] = _M
		}
	}
	if n > 0 {
		x[n-1] |= 1 << (_W - 1)
		if kind == 2 {
			x[0] |= 1
		}
	}
	return x.norm()
}

// batchTestValues returns signed and zero operands whose lengths cover
// 1 word, the multiplication thresholds, and 256, 1024 and 2048 bits ±1 word.
func batchTestValues(r *rand.Rand) []*Int {
	words := []int{1, 2, basicSqrThreshold, karatsubaThreshold - 1, karatsubaThreshold, karatsubaThreshold + 1, karatsubaSqrThreshold}
	for _, bits := range []int{256, 1024, 2048} {
		w := bits / _W
		words = append(words, w-1, w, w+1)
	}
	vals := []*Int{new(Int), NewInt(1), NewInt(-1)}
	for i, n := range words {
		for kind := range 3 {
			vals = append(vals, &Int{abs: batchNat(r, n, kind), neg: (i+kind)%2 == 1})
		}
	}
	return vals
}

// cloneInts returns copies of s; repeated pointers in s map to one copy,
// so that pointer identity (x == y selects squaring) is preserved.
func cloneInts(s []*Int) []*Int {
	m := make(map[*Int]*Int)
	c := make([]*Int, len(s))
	for i, x := range s {
		if x == nil {
			continue
		}
		if m[x] == nil {
			m[x] = new(Int).Set(x)
		}
		c[i] = m[x]
	}
	return c
}

func normalized(x *Int) bool {
	if len(x.abs) == 0 {
		return !x.neg
	}
	return x.abs[len(x.abs)-1] != 0
}

// sentinels returns n distinct outputs holding a recognizable value.
func sentinels(n int) []*Int {
	z := make([]*Int, n)
	for i := range z {
		z[i] = NewInt(-12345)
	}
	return z
}

func checkInts(t *testing.T, name string, got, want []*Int) {
	t.Helper()
	for i := range want {
		if !normalized(got[i]) || got[i].Cmp(want[i]) != 0 {
			t.Errorf("%s: item %d = %v; want %v", name, i, ifmt(got[i]), ifmt(want[i]))
		}
	}
}

func mustPanic(t *testing.T, name string, f func()) {
	t.Helper()
	defer func() {
		if recover() == nil {
			t.Errorf("%s did not panic", name)
		}
	}()
	f()
}

func TestMulSqrShapes(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	shapes := [][2]int{
		{1, 1}, {2, 1}, {3, 2}, {39, 40}, {40, 40}, {100, 100}, {999, 1000},
		{1000, 1}, {20000, 1}, // huge by one word
		{3000, 50}, {5000, 41}, {4096, 1000}, // unbalanced
	}
	if !testing.Short() {
		shapes = append(shapes, [2]int{1 << 14, 1 << 14}, [2]int{1 << 14, 1})
	}
	for _, s := range shapes {
		for kind := range 3 {
			if kind > 0 && s[0] > 5000 {
				break
			}
			x, y := batchNat(r, s[0], kind), batchNat(r, s[1], (kind+1)%3)
			cx, cy := nat(nil).set(x), nat(nil).set(y)
			want := nat(nil).mulCPU(nil, cx, cy)
			if s[0]*s[1] <= 1e6 {
				w := make(nat, len(cx)+len(cy))
				basicMul(w, cx, cy)
				if w.norm().cmp(want) != 0 {
					t.Fatalf("%v: mulCPU disagrees with basicMul", s)
				}
			}
			for _, swap := range []bool{false, true} {
				a, b := x, y
				if swap {
					a, b = y, x
				}
				if got := nat(nil).mul(nil, a, b); got.cmp(want) != 0 {
					t.Errorf("%v swap=%v kind=%d: mul wrong", s, swap, kind)
				}
			}
			// In place, z aliasing x.
			z := nat(nil).set(x)
			if z = z.mul(nil, z, y); z.cmp(want) != 0 || y.cmp(cy) != 0 {
				t.Errorf("%v kind=%d: in-place mul wrong", s, kind)
			}
			// Squares: nat.sqr and Int.Mul(x, x), against a product of copies.
			wantSq := nat(nil).mulCPU(nil, cx, nat(nil).set(cx))
			if got := nat(nil).sqr(nil, x); got.cmp(wantSq) != 0 {
				t.Errorf("%v kind=%d: sqr wrong", s, kind)
			}
			xi := &Int{abs: nat(nil).set(x), neg: kind == 1}
			if xi.Mul(xi, xi); xi.abs.cmp(wantSq) != 0 || xi.neg {
				t.Errorf("%v kind=%d: Int.Mul(x, x) wrong", s, kind)
			}
			if x.cmp(cx) != 0 || y.cmp(cy) != 0 {
				t.Fatalf("%v kind=%d: inputs modified", s, kind)
			}
		}
	}
}

func TestMulBatch(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	vals := batchTestValues(r)
	var x, y []*Int
	for _, a := range vals {
		for _, b := range vals {
			x, y = append(x, a), append(y, b)
		}
		x, y = append(x, a), append(y, a) // pointer identity: square
	}
	for _, n := range []int{0, 1, len(x)} {
		x, y := x[:n], y[:n]
		cx, cy := cloneInts(x), cloneInts(y)
		want := make([]*Int, n)
		for i := range want {
			want[i] = new(Int).Mul(cx[i], cy[i])
		}
		z := sentinels(n)
		mulBatch(z, x, y)
		checkInts(t, fmt.Sprintf("mulBatch n=%d", n), z, want)
		checkInts(t, "mulBatch inputs", x, cx)
	}
	mustPanic(t, "mulBatch length mismatch", func() { mulBatch(sentinels(2), x[:2], y[:1]) })
}

func TestMulBatchAlias(t *testing.T) {
	r := rand.New(rand.NewSource(5))
	a := &Int{abs: batchNat(r, 40, 0)}
	b := &Int{abs: batchNat(r, 33, 1), neg: true}
	c := &Int{abs: batchNat(r, 5, 0)}
	d := NewInt(7)
	ca, cb, cc := new(Int).Set(a), new(Int).Set(b), new(Int).Set(c)
	// z[0] is its own input and a later item's input, z[1] squares in
	// place, z[2] is its own y and an earlier item's input, and z[3] is
	// written twice (the last item wins).
	x := []*Int{a, b, a, c, b}
	y := []*Int{b, b, c, a, c}
	z := []*Int{a, b, c, d, d}
	mulBatch(z, x, y)
	want := []*Int{
		new(Int).Mul(ca, cb), new(Int).Mul(cb, cb), new(Int).Mul(ca, cc),
		new(Int).Mul(cb, cc), new(Int).Mul(cb, cc),
	}
	checkInts(t, "mulBatch alias", z, want)
}

func TestMulPairsBatch(t *testing.T) {
	r := rand.New(rand.NewSource(7))
	vals := batchTestValues(r)
	pick := func() *Int { return vals[r.Intn(len(vals))] }
	const n = 150
	var a, b, c, d []*Int
	for i := range n {
		ai, ci := pick(), pick()
		bi, di := pick(), pick()
		if i%5 == 0 {
			bi = ai // square
		}
		a, b, c, d = append(a, ai), append(b, bi), append(c, ci), append(d, di)
	}
	ca, cb, cc, cd := cloneInts(a), cloneInts(b), cloneInts(c), cloneInts(d)
	want := make([]*Int, n)
	for i := range want {
		want[i] = new(Int).Mul(new(Int).Mul(ca[i], cb[i]), new(Int).Mul(cc[i], cd[i]))
	}
	z := sentinels(n)
	z[0], z[1] = a[0], d[2] // own input, later item's input
	mulPairsBatch(z, a, b, c, d)
	checkInts(t, "mulPairsBatch", z, want)
	mulPairsBatch(nil, nil, nil, nil, nil)
	mustPanic(t, "mulPairsBatch length mismatch", func() { mulPairsBatch(z[:1], a[:1], b[:1], c[:1], d[:2]) })
}

// expBatchTestItems returns Exp operands covering every CPU-only case
// and the eligible domain.
func expBatchTestItems(r *rand.Rand) (x, y, m []*Int) {
	odd := func(bits int) *Int {
		v := &Int{abs: batchNat(r, (bits+_W-1)/_W, 0)}
		v.abs[0] |= 1
		return v
	}
	p127 := new(Int).Sub(new(Int).Lsh(intOne, 127), intOne)
	mods := []*Int{
		nil, new(Int), NewInt(1), NewInt(-1), NewInt(2), NewInt(-7), NewInt(97), NewInt(1 << 40),
		NewInt(3 * 5 * 7 * 11), p127, new(Int).Neg(p127), odd(256), odd(1024), odd(2048),
		&Int{abs: batchNat(r, 256/_W, 1)}, // 2^256-1
		new(Int).Lsh(odd(200), 56),        // even, not a power of two
	}
	for _, mi := range mods {
		var am *Int // |m|, or 2^128 when m is nil or 0
		if mi == nil || len(mi.abs) == 0 {
			am = new(Int).Lsh(intOne, 128)
		} else {
			am = new(Int).Abs(mi)
		}
		bits := am.BitLen()
		rnd := new(Int).Rand(r, am)
		bases := []*Int{
			new(Int), NewInt(1), NewInt(-1), NewInt(2), rnd, new(Int).Neg(rnd),
			new(Int).Sub(am, intOne), am, new(Int).Add(am, intOne),
			new(Int).Mul(am, NewInt(3)), // non-invertible, and >= m
		}
		exps := []*Int{new(Int), NewInt(1), NewInt(2), NewInt(-1), NewInt(-3), NewInt(100)}
		if mi != nil && len(mi.abs) > 0 { // keep unreduced powers small
			exps = append(exps, NewInt(65537), &Int{abs: batchNat(r, (min(bits, 256)+_W-1)/_W, 0)})
		}
		for _, xi := range bases {
			for _, yi := range exps {
				x, y, m = append(x, xi), append(y, yi), append(m, mi)
			}
		}
	}
	// One full-width 2048-bit exponentiation.
	m2048 := odd(2048)
	x = append(x, new(Int).Rsh(m2048, 1))
	y = append(y, &Int{abs: batchNat(r, 2048/_W, 0)})
	m = append(m, m2048)
	return x, y, m
}

func TestExpBatch(t *testing.T) {
	r := rand.New(rand.NewSource(9))
	x, y, m := expBatchTestItems(r)
	cx, cy, cm := cloneInts(x), cloneInts(y), cloneInts(m)
	n := len(x)
	want := make([]*Int, n)
	var eligible, ineligible int
	for i := range want {
		want[i] = NewInt(-12345).Exp(cx[i], cy[i], cm[i])
		if expBatchEligible(x[i], y[i], m[i]) {
			eligible++
			if want[i] == nil {
				t.Fatalf("item %d: eligible, but Exp fails", i)
			}
		} else {
			ineligible++
		}
	}
	if eligible == 0 || ineligible == 0 {
		t.Fatalf("eligible = %d, ineligible = %d; want a mixed batch", eligible, ineligible)
	}

	check := func(name string, z []*Int, ok []bool) {
		t.Helper()
		for i := range want {
			if ok[i] != (want[i] != nil) {
				t.Errorf("%s: item %d: ok = %v; want %v", name, i, ok[i], want[i] != nil)
			}
		}
		w := make([]*Int, n)
		for i := range w {
			if w[i] = want[i]; w[i] == nil {
				w[i] = NewInt(-12345) // unchanged
			}
		}
		checkInts(t, name, z, w)
		checkInts(t, name+" inputs", x, cx)
		checkInts(t, name+" inputs", y, cy)
	}
	z := sentinels(n)
	check("expBatch", z, expBatch(z, x, y, m))

	// The staging used by a device route: a device that fails after
	// scribbling on its outputs, and one that succeeds.
	z = sentinels(n)
	check("expBatchStaged failing device", z, expBatchStaged(z, x, y, m, func(tt []Int, idx []int) bool {
		for _, i := range idx {
			if !expBatchEligible(x[i], y[i], m[i]) {
				t.Errorf("device got ineligible item %d", i)
			}
			tt[i].SetInt64(99)
		}
		return false
	}))
	z = sentinels(n)
	check("expBatchStaged device", z, expBatchStaged(z, x, y, m, func(tt []Int, idx []int) bool {
		for _, i := range idx {
			// The binary method, unless that is too slow.
			tt[i].abs = tt[i].abs.expNN(nil, x[i].abs, y[i].abs, m[i].abs, y[i].BitLen() <= 256)
		}
		return true
	}))

	for _, k := range []int{0, 1} {
		ok := expBatch(sentinels(k), x[:k], y[:k], m[:k])
		if len(ok) != k {
			t.Errorf("expBatch of %d items: len(ok) = %d", k, len(ok))
		}
	}
	mustPanic(t, "expBatch length mismatch", func() { expBatch(sentinels(1), x[:1], y[:1], m[:2]) })
}

func TestExpBatchAlias(t *testing.T) {
	m1, m2 := NewInt(1000003), NewInt(-998244353)
	a, b, c := NewInt(123456789), NewInt(-5), NewInt(65537)
	ca, cb, cc, cm1, cm2 := new(Int).Set(a), new(Int).Set(b), new(Int).Set(c), new(Int).Set(m1), new(Int).Set(m2)
	// z[0] is its own and later items' modulus, z[1] its own base and a
	// later item's exponent, z[2] its own base and exponent and earlier
	// items' exponent, and item 3 fails (-5 is not invertible modulo 10),
	// leaving z[3] unchanged.
	x := []*Int{a, b, c, b, a}
	y := []*Int{c, c, c, NewInt(-1), b}
	m := []*Int{m1, m2, m1, NewInt(10), m1}
	z := []*Int{m1, b, c, NewInt(42), NewInt(0)}
	ok := expBatch(z, x, y, m)
	want := []*Int{
		new(Int).Exp(ca, cc, cm1), new(Int).Exp(cb, cc, cm2), new(Int).Exp(cc, cc, cm1),
		NewInt(42), new(Int).Exp(ca, cb, cm1),
	}
	if !slices.Equal(ok, []bool{true, true, true, false, true}) {
		t.Errorf("ok = %v", ok)
	}
	checkInts(t, "expBatch alias", z, want)
}

var batchPrimeInputs = []string{
	// Strong pseudoprimes to base 2 (A001262) and Carmichael numbers.
	"2047", "3277", "4033", "4681", "8321", "15841", "29341", "42799", "49141", "52633", "65281",
	"74665", "80581", "85489", "88357", "90751", "561", "1105", "1729", "2465", "2821", "6601",
	"8911", "41041", "62745", "63973", "75361", "101101", "126217", "172081", "188461", "278545",
	"294409", "314821", "334153", "340561", "399001", "410041", "449065", "488881", "512461",
	"3825123056546413051", // strong pseudoprime to bases 2 through 23
	// Extra strong Lucas pseudoprimes (A217719).
	"989", "3239", "5777", "10877", "27971", "29681", "30739", "31631", "39059",
	// Composites that survive the trial division: 59*61, 1000003*1000033, 2^64+1.
	"3599", "1000036000099", "18446744073709551617",
	// Negative, even, and 2^128-1 (divisible by 3).
	"-2", "-3", "-1000003", "18446744073709551616", "340282366920938463463374607431768211455",
}

func batchPrimeTestInputs() []*Int {
	var x []*Int
	for i := int64(-3); i < 300; i++ {
		x = append(x, NewInt(i))
	}
	big := func(s string) *Int {
		v, ok := new(Int).SetString(strings.Map(cutSpace, s), 10)
		if !ok {
			panic("bad test input " + s)
		}
		return v
	}
	for _, list := range [][]string{primes, composites, batchPrimeInputs} {
		for _, s := range list {
			x = append(x, big(s))
		}
	}
	// Composites that fail only the trial division (3 and 53 times big
	// primes), a big semiprime that survives it, and a negative prime.
	p1, p2 := big(primes[len(primes)-1]), big(primes[len(primes)-2])
	x = append(x, new(Int).Mul(p1, NewInt(3)), new(Int).Mul(p2, NewInt(53)), new(Int).Mul(p1, p2), new(Int).Neg(p1))
	return x
}

func TestProbablyPrimeBatch(t *testing.T) {
	x := batchPrimeTestInputs()
	cx := cloneInts(x)
	for _, n := range []int{0, 1, 5, 20} {
		if testing.Short() && n > 5 {
			continue
		}
		got := probablyPrimeBatch(x, n)
		var nprime int
		for i := range x {
			want := cx[i].ProbablyPrime(n)
			if got[i] != want {
				t.Errorf("n=%d: probablyPrimeBatch(%v) = %v; want %v", n, cx[i], got[i], want)
			}
			if want {
				nprime++
			}
		}
		if nprime == 0 || nprime == len(x) {
			t.Fatalf("n=%d: %d of %d inputs prime; want a mix", n, nprime, len(x))
		}
		checkInts(t, "probablyPrimeBatch inputs", x, cx)
	}
	if got := probablyPrimeBatch(nil, 3); len(got) != 0 {
		t.Errorf("probablyPrimeBatch(nil) = %v", got)
	}
	if got := probablyPrimeBatch(x[2:3], 3); len(got) != 1 || got[0] {
		t.Errorf("probablyPrimeBatch([-1]) = %v", got)
	}
	mustPanic(t, "probablyPrimeBatch(n < 0)", func() { probablyPrimeBatch(x[:1], -1) })
}

// TestProbablyPrimeBatchStages checks the Miller-Rabin stage data, and that
// a stage evaluating every (candidate, base) pair on its own, as a device
// would, gives the results of ProbablyPrime.
func TestProbablyPrimeBatchStages(t *testing.T) {
	stk := getStack()
	defer stk.free()
	x := batchPrimeTestInputs()
	for _, n := range []int{0, 1, 5} {
		var calls int
		got := probablyPrimeBatchStages(x, n, func(jobs []millerRabinJob) []bool {
			calls++
			pass := make([]bool, len(jobs))
			for j := range jobs {
				job := &jobs[j]
				if len(job.bases) != n+1 || job.bases[n].cmp(natTwo) != 0 {
					t.Fatalf("n=%d job %d: %d bases, last %v", n, j, len(job.bases), job.bases[len(job.bases)-1])
				}
				if job.q[0]&1 == 0 || nat(nil).lsh(job.q, job.k).cmp(job.nm1) != 0 || nat(nil).add(job.nm1, natOne).cmp(job.n) != 0 {
					t.Fatalf("n=%d job %d: bad q, k", n, j)
				}
				pass[j] = true
				for _, base := range job.bases {
					mr := job.n.millerRabinSetup()
					if !mr.round(stk, base) {
						pass[j] = false
					}
				}
				if want := job.n.probablyPrimeMillerRabin(stk, n+1, true); pass[j] != want || job.rounds(stk) != want {
					t.Errorf("n=%d: Miller-Rabin of %v = %v; want %v", n, &Int{abs: job.n}, pass[j], want)
				}
			}
			return pass
		})
		if calls != 1 {
			t.Errorf("n=%d: %d stage calls", n, calls)
		}
		for i := range x {
			if want := x[i].ProbablyPrime(n); got[i] != want {
				t.Errorf("n=%d: staged batch of %v = %v; want %v", n, x[i], got[i], want)
			}
		}
	}
}

type modInverseCase struct {
	name string
	n    *Int
	g    []*Int
}

func modInverseCases(r *rand.Rand) []modInverseCase {
	mersenne := func(p uint) *Int { return new(Int).Sub(new(Int).Lsh(intOne, p), intOne) }
	p127, p521 := mersenne(127), mersenne(521)
	semi := new(Int).Mul(p127, mersenne(89))
	var cases []modInverseCase
	for _, n := range []struct {
		name    string
		n       *Int
		factors []int64 // small factors, for non-units
	}{
		{"prime101", NewInt(101), nil},
		{"p127", p127, nil},
		{"p521", p521, nil},
		{"3^50", new(Int).Exp(NewInt(3), NewInt(50), nil), []int64{3}},
		{"101^7", new(Int).Exp(NewInt(101), NewInt(7), nil), []int64{101}},
		{"2^100", new(Int).Lsh(intOne, 100), []int64{2}},
		{"30030", NewInt(30030), []int64{2, 3, 5, 7, 11, 13}},
		{"2^256-1", new(Int).Sub(new(Int).Lsh(intOne, 256), intOne), []int64{3, 5, 17, 257}},
		{"semiprime", semi, nil},
		{"-semiprime", new(Int).Neg(semi), nil},
		{"2^64*3*5*7*p127", new(Int).Mul(new(Int).Lsh(NewInt(105), 64), p127), []int64{2, 3, 5, 7}},
		{"2", NewInt(2), []int64{2}},
		{"1", NewInt(1), nil},
		{"-1", NewInt(-1), nil},
	} {
		an := new(Int).Abs(n.n)
		unit := func() *Int {
			for {
				g := new(Int).Rand(r, an)
				if new(Int).GCD(nil, nil, g, an).Cmp(intOne) == 0 {
					return g
				}
			}
		}
		nonunit := func(i int) *Int {
			switch {
			case len(n.factors) > 0:
				f := NewInt(n.factors[i%len(n.factors)])
				return new(Int).Mul(f, new(Int).Rand(r, new(Int).Quo(an, f)))
			case n.n.Cmp(semi) == 0 || n.n.Cmp(new(Int).Neg(semi)) == 0:
				return new(Int).Mul(p127, NewInt(int64(i+1)))
			}
			return new(Int).Mul(an, NewInt(int64(i))) // multiples of a prime
		}
		var mixed, units, nonunits []*Int
		for i := range 40 {
			u := unit()
			units = append(units, u)
			nonunits = append(nonunits, nonunit(i))
			switch i % 8 {
			case 0:
				mixed = append(mixed, new(Int))
			case 1:
				mixed = append(mixed, nonunit(i))
			case 2:
				mixed = append(mixed, new(Int).Neg(u))
			case 3:
				mixed = append(mixed, new(Int).Add(u, new(Int).Mul(an, NewInt(int64(i))))) // >= |n|
			case 4:
				mixed = append(mixed, NewInt(1), new(Int).Sub(an, intOne), new(Int).Set(an))
			case 5:
				mixed = append(mixed, new(Int).Neg(nonunit(i)))
			default:
				mixed = append(mixed, u)
			}
		}
		cases = append(cases,
			modInverseCase{n.name + "/mixed", n.n, mixed},
			modInverseCase{n.name + "/units", n.n, units},
			modInverseCase{n.name + "/nonunits", n.n, nonunits})
	}
	cases = append(cases, modInverseCase{"0/nonneg", new(Int), []*Int{NewInt(1), new(Int), NewInt(5), NewInt(1), p127}})
	return cases
}

func TestModInverseBatch(t *testing.T) {
	r := rand.New(rand.NewSource(11))
	impls := []struct {
		name string
		f    func(z, g []*Int, n *Int) []bool
	}{
		{"modInverseBatch", modInverseBatch},
		{"independent", modInverseBatchIndependent},
		{"tree", modInverseBatchCPU},
	}
	for _, c := range modInverseCases(r) {
		// Prefixes of several lengths give different tree shapes.
		for _, k := range []int{0, 1, 2, 3, 5, 8, 33, len(c.g)} {
			g := c.g[:min(k, len(c.g))]
			cg, cn := cloneInts(g), new(Int).Set(c.n)
			want := make([]*Int, len(g))
			wantOK := make([]bool, len(g))
			for i := range g {
				want[i] = NewInt(-12345)
				wantOK[i] = want[i].ModInverse(cg[i], cn) != nil
			}
			for _, impl := range impls {
				z := sentinels(len(g))
				ok := impl.f(z, g, c.n)
				name := fmt.Sprintf("%s %s k=%d", impl.name, c.name, len(g))
				if !slices.Equal(ok, wantOK) {
					t.Errorf("%s: ok = %v; want %v", name, ok, wantOK)
				}
				checkInts(t, name, z, want)
				checkInts(t, name+" inputs", g, cg)
				checkInts(t, name+" modulus", []*Int{c.n}, []*Int{cn})
			}
		}
	}
	// n == 0 with a negative g panics like ModInverse, before writing.
	z := sentinels(2)
	mustPanic(t, "modInverseBatch(n = 0, g < 0)", func() { modInverseBatch(z, []*Int{NewInt(1), NewInt(-1)}, new(Int)) })
	checkInts(t, "modInverseBatch after panic", z, sentinels(2))
	mustPanic(t, "modInverseBatch length mismatch", func() { modInverseBatch(z, z[:1], NewInt(7)) })
}

func TestModInverseBatchAlias(t *testing.T) {
	n := NewInt(3 * 1000003)
	a, b, c, d := NewInt(10), NewInt(-7), NewInt(6), NewInt(5)
	ca, cb, cd, cn := new(Int).Set(a), new(Int).Set(b), new(Int).Set(d), new(Int).Set(n)
	// z[0] is its own and later items' input, z[1] a later item's input,
	// item 2 fails (6 is not a unit) leaving z[2] unchanged, z[3] is the
	// modulus, and items 4 and 5 share an output.
	e := NewInt(1)
	g := []*Int{a, b, c, d, a, a}
	z := []*Int{a, d, NewInt(42), n, e, e}
	ok := modInverseBatch(z, g, n)
	inv := func(x *Int) *Int { return new(Int).ModInverse(x, cn) }
	if !slices.Equal(ok, []bool{true, true, false, true, true, true}) {
		t.Errorf("ok = %v", ok)
	}
	checkInts(t, "modInverseBatch alias", z, []*Int{inv(ca), inv(cb), NewInt(42), inv(cd), inv(ca), inv(ca)})
}

func TestParallelBatch(t *testing.T) {
	for _, n := range []int{0, 1, 2, 7, 100, 10000} {
		seen := make([]int32, n)
		var mu sync.Mutex
		parallelBatch(n, func(lo, hi int) {
			mu.Lock()
			defer mu.Unlock()
			for i := lo; i < hi; i++ {
				seen[i]++
			}
		})
		for i, s := range seen {
			if s != 1 {
				t.Fatalf("n=%d: index %d visited %d times", n, i, s)
			}
		}
	}
}

// Batch benchmarks. Names, data and completed work are the same in every
// build: serial calls the scalar API in a loop, workers calls it on
// GOMAXPROCS goroutines (parallelBatch), and selected calls the
// build-selected batch entry. Inputs are deterministic and built before
// the timed loop.

var batchBenchBits = []int{256, 1024, 2048}

// benchBits returns a pseudo-random value of exactly bits bits.
func benchBits(r *rand.Rand, bits int) *Int {
	x := &Int{abs: make(nat, (bits+_W-1)/_W)}
	for i := range x.abs {
		x.abs[i] = Word(r.Uint64())
	}
	x.abs = x.abs.trunc(x.abs, uint(bits))
	x.abs = x.abs.setBit(x.abs, uint(bits-1), 1)
	return x
}

func benchInts(n int, f func(i int) *Int) []*Int {
	s := make([]*Int, n)
	for i := range s {
		s[i] = f(i)
	}
	return s
}

func newInts(n int) []*Int { return benchInts(n, func(int) *Int { return new(Int) }) }

type batchBench struct {
	name string
	f    func()
}

// benchBatch runs serial, workers and selected (and any extra cases) for a
// batch of jobs, where item(i) computes job i with the scalar API.
func benchBatch(b *testing.B, jobs int, item func(i int), selected func(), extra ...batchBench) {
	cases := []batchBench{
		{"serial", func() {
			for i := range jobs {
				item(i)
			}
		}},
		{"workers", func() {
			parallelBatch(jobs, func(lo, hi int) {
				for i := lo; i < hi; i++ {
					item(i)
				}
			})
		}},
		{"selected", selected},
	}
	for _, c := range append(cases, extra...) {
		b.Run(c.name, func(b *testing.B) {
			b.ReportAllocs()
			dt := &batchDeviceTime
			k0, c0, p0 := dt.kernel.Load(), dt.copy.Load(), dt.pack.Load()
			for b.Loop() {
				c.f()
			}
			b.ReportMetric(float64(jobs)*float64(b.N)/b.Elapsed().Seconds(), "jobs/s")
			// Device stage times (cuda build only), within ns/op.
			for _, m := range []struct {
				ns   int64
				unit string
			}{
				{dt.kernel.Load() - k0, "kernel-ns/op"},
				{dt.copy.Load() - c0, "copy-ns/op"},
				{dt.pack.Load() - p0, "pack-ns/op"},
			} {
				if m.ns != 0 {
					b.ReportMetric(float64(m.ns)/float64(b.N), m.unit)
				}
			}
		})
	}
}

// Batch sizes: one job, a warp-sized and a block-sized batch, and batches
// that need tens to hundreds of thousands of GPU threads to occupy a large
// device. The largest sizes are left out where the serial CPU loop alone
// would take tens of seconds per iteration.
var mulBatchJobs = []int{1, 16, 256, 4096, 65536}

func BenchmarkMulBatch(b *testing.B) {
	for _, bits := range batchBenchBits {
		for _, jobs := range mulBatchJobs {
			b.Run(fmt.Sprintf("bits=%d/jobs=%d", bits, jobs), func(b *testing.B) {
				r := rand.New(rand.NewSource(int64(bits)))
				x := benchInts(jobs, func(int) *Int { return benchBits(r, bits) })
				y := benchInts(jobs, func(int) *Int { return benchBits(r, bits) })
				z := newInts(jobs)
				benchBatch(b, jobs, func(i int) { z[i].Mul(x[i], y[i]) },
					func() { mulBatch(z, x, y) })
			})
		}
	}
}

func BenchmarkMulPairsBatch(b *testing.B) {
	for _, bits := range batchBenchBits {
		for _, jobs := range mulBatchJobs {
			b.Run(fmt.Sprintf("bits=%d/jobs=%d", bits, jobs), func(b *testing.B) {
				r := rand.New(rand.NewSource(int64(bits)))
				in := make([][]*Int, 4)
				for k := range in {
					in[k] = benchInts(jobs, func(int) *Int { return benchBits(r, bits) })
				}
				z, ab, cd := newInts(jobs), newInts(jobs), newInts(jobs)
				benchBatch(b, jobs, func(i int) {
					z[i].Mul(ab[i].Mul(in[0][i], in[1][i]), cd[i].Mul(in[2][i], in[3][i]))
				}, func() { mulPairsBatch(z, in[0], in[1], in[2], in[3]) },
					// The same work as three batches whose inner products
					// return to the host; selected keeps them on the device
					// in the cuda build.
					batchBench{"hostrounds", func() {
						mulBatch(ab, in[0], in[1])
						mulBatch(cd, in[2], in[3])
						mulBatch(z, ab, cd)
					}})
			})
		}
	}
}

func BenchmarkExpBatch(b *testing.B) {
	for _, mod := range []string{"same", "vary"} {
		for _, e := range []string{"65537", "full"} {
			for _, bits := range batchBenchBits {
				jobs := []int{1, 16, 256, 4096, 65536}
				if e == "full" {
					// A full-width 2048-bit Exp takes about 3ms on one core.
					jobs = []int{1, 16, 256, 4096}
					if bits == 2048 {
						// One thread per job: 1024 jobs are 32 warps, and
						// a GPU with 38 multiprocessors runs 1824.
						jobs = []int{1, 16, 256, 1024, 4096, 16384}
					}
				}
				for _, jobs := range jobs {
					b.Run(fmt.Sprintf("mod=%s/e=%s/bits=%d/jobs=%d", mod, e, bits, jobs), func(b *testing.B) {
						r := rand.New(rand.NewSource(int64(bits)))
						odd := func(int) *Int {
							m := benchBits(r, bits)
							m.abs[0] |= 1
							return m
						}
						var m []*Int
						if mod == "same" {
							m0 := odd(0)
							m = benchInts(jobs, func(int) *Int { return m0 })
						} else {
							m = benchInts(jobs, odd)
						}
						x := benchInts(jobs, func(i int) *Int { return new(Int).Rand(r, m[i]) })
						y := benchInts(jobs, func(int) *Int {
							if e == "65537" {
								return NewInt(65537)
							}
							return benchBits(r, bits)
						})
						for i := range x {
							if !expBatchEligible(x[i], y[i], m[i]) {
								b.Fatalf("item %d not eligible", i)
							}
						}
						z := newInts(jobs)
						benchBatch(b, jobs, func(i int) { z[i].Exp(x[i], y[i], m[i]) },
							func() { expBatch(z, x, y, m) })
					})
				}
			}
		}
	}
}

// benchPrimes returns k primes of the given bit length, found by a
// deterministic search.
var benchPrimes = sync.OnceValue(func() map[int][]*Int {
	ps := make(map[int][]*Int)
	for _, bits := range batchBenchBits {
		r := rand.New(rand.NewSource(int64(bits)))
		for range 4 {
			p := benchBits(r, bits)
			p.abs[0] |= 1
			for !p.ProbablyPrime(0) {
				p.Add(p, NewInt(2))
			}
			ps[bits] = append(ps[bits], p)
		}
	}
	return ps
})

// probablyPrimeBenchInputs returns jobs inputs of the given bit length:
// in each group of 8, four easy composites (decided by the filters of
// ProbablyPrime), three composites that pass the filters and fail
// Miller-Rabin base 2, and one prime from a pool of 4.
func probablyPrimeBenchInputs(bits, jobs int) []*Int {
	stk := getStack()
	defer stk.free()
	r := rand.New(rand.NewSource(int64(bits)))
	primes := benchPrimes()[bits]
	return benchInts(jobs, func(i int) *Int {
		switch k := i % 8; {
		case k == 7:
			return primes[(i/8)%len(primes)]
		case k < 4:
			for {
				if x := benchBits(r, bits); func() bool { _, done := x.probablyPrimeFilter(); return done }() {
					return x
				}
			}
		default:
			for {
				x := benchBits(r, bits)
				if _, done := x.probablyPrimeFilter(); !done && !x.abs.probablyPrimeMillerRabin(stk, 1, true) {
					return x
				}
			}
		}
	})
}

func BenchmarkProbablyPrimeBatch(b *testing.B) {
	const n = 20
	for _, bits := range batchBenchBits {
		jobs := []int{1, 16, 256, 4096}
		if bits == 2048 {
			jobs = []int{1, 16, 256} // a 2048-bit prime takes about 80ms on one core
		}
		for _, jobs := range jobs {
			b.Run(fmt.Sprintf("bits=%d/jobs=%d", bits, jobs), func(b *testing.B) {
				x := probablyPrimeBenchInputs(bits, jobs)
				res := make([]bool, jobs)
				benchBatch(b, jobs, func(i int) { res[i] = x[i].ProbablyPrime(n) },
					func() { copy(res, probablyPrimeBatch(x, n)) })
			})
		}
	}
}

// BenchmarkModInverseBatch inverts under a composite modulus n = 65521·r:
// all units, or with every 16th item a zero or a multiple of 65521.
// serial is the independent-calls baseline; cpubatch is the CPU batch
// algorithm in every build (selected is the same code in the default build).
func BenchmarkModInverseBatch(b *testing.B) {
	for _, g := range []string{"units", "nonunits"} {
		for _, bits := range batchBenchBits {
			for _, jobs := range []int{1, 16, 256, 4096, 65536} {
				b.Run(fmt.Sprintf("g=%s/bits=%d/jobs=%d", g, bits, jobs), func(b *testing.B) {
					r := rand.New(rand.NewSource(int64(bits)))
					f := NewInt(65521)
					n := benchBits(r, bits-16)
					n.abs[0] |= 1
					n.Mul(n, f)
					x := benchInts(jobs, func(i int) *Int {
						if g == "nonunits" && i%16 == 15 {
							if i%32 == 31 {
								return new(Int)
							}
							return new(Int).Mul(f, NewInt(int64(i)))
						}
						for {
							u := new(Int).Rand(r, n)
							if new(Int).GCD(nil, nil, u, n).Cmp(intOne) == 0 {
								return u
							}
						}
					})
					z := newInts(jobs)
					benchBatch(b, jobs, func(i int) { z[i].ModInverse(x[i], n) },
						func() { modInverseBatch(z, x, n) },
						batchBench{"cpubatch", func() { modInverseBatchCPU(z, x, n) }})
				})
			}
		}
	}
}
