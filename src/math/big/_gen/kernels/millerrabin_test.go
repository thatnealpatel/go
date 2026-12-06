// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernels

// MillerRabin(tx, ty uint32, v, p, c, s []uint32, n, pairs uint32)
//
// One Miller-Rabin round per (candidate, base) pair, for odd candidates
// N_i >= 3 of at most n limbs (R = 2^(32n)).
//
//	c  in       candidate records of rl = 4n+2 words; record i at c[i*rl:]:
//	            [0, n)      N_i
//	            [n, 2n)     R^2 mod N_i
//	            [2n, 3n)    R mod N_i
//	            [3n, 4n)    q_i, where N_i - 1 = q_i·2^k_i, q_i odd
//	            4n          mp_i = -N_i^-1 mod 2^32
//	            4n+1        k_i >= 1
//	p  in       pairs records of n+1 words; record t at p[t*(n+1):]:
//	            candidate number i, then the base x_t (n limbs), x_t < N_i
//	v  out      pairs words: v[t] = 1 if N_i passes the round with base
//	            x_t, else 0
//	s  scratch  pairs*(5n+1): thread t uses s[t*(5n+1) : (t+1)*(5n+1)] as
//	            slots X, Y, NM1, A of n words and T of n+1 words
//
// Launch: pair tx; ty must be 0; any grid with gx*bx >= pairs (threads
// with ty > 0 do nothing). Thread t sets NM1 = N - (R mod N), the
// Montgomery form of N-1, and A = R mod N, the Montgomery form of 1; then
// with the CIOS step of MontExp: X = x·R^2·R^-1; for each of the 32n bits
// of q from the top, A = A·A·R^-1 and, if the bit is set, A = A·X·R^-1;
// so A is the Montgomery form of y = x^q mod N. Comparing fully reduced
// Montgomery forms, it accepts if y = 1 or y = N-1; otherwise it squares
// A up to k-1 times, accepting at the first y = N-1 and rejecting at the
// first y = 1; it rejects if neither occurs. This gives the result of
// (*millerRabin).round in math/big/prime.go for base x (round tests
// y = 1 before y = N-1 inside the loop; for N >= 3 the results agree).
// Preconditions: N_i odd, N_i >= 3, the record values as above; every
// candidate number < len(c)/rl; x_t < N_i; buffer lengths at least as
// above, all < 2^32 (and 64n+k_i < 2^32).
// Footprint of thread t: reads its pair record, its candidate's whole
// record and its scratch; writes its scratch and v[t]. Pairs may share a
// candidate. v and s must not overlap each other, p or c; p and c may
// overlap.

import (
	"math/big"
	"math/rand/v2"
	"testing"
)

// mrRound computes the result of (*millerRabin).round in
// math/big/prime.go for odd n >= 3 and base x.
func mrRound(n, x *big.Int) bool {
	one := big.NewInt(1)
	nm1 := new(big.Int).Sub(n, one)
	k := nm1.TrailingZeroBits()
	q := new(big.Int).Rsh(nm1, k)
	y := new(big.Int).Exp(x, q, n)
	if y.Cmp(one) == 0 || y.Cmp(nm1) == 0 {
		return true
	}
	for j := uint(1); j < k; j++ {
		y.Mul(y, y).Mod(y, n)
		if y.Cmp(nm1) == 0 {
			return true
		}
		if y.Cmp(one) == 0 {
			return false
		}
	}
	return false
}

type mrPair struct {
	cand int
	x    *big.Int
}

// checkMillerRabin runs one MillerRabin launch with candidates of at
// most n limbs and compares each verdict with mrRound. It returns the
// verdicts.
func checkMillerRabin(t *testing.T, n int, cands []*big.Int, pairs []mrPair) []bool {
	t.Helper()
	var c, p []uint32
	for _, nn := range cands {
		mp, rr, rm := montParams(nn, n)
		nm1 := new(big.Int).Sub(nn, big.NewInt(1))
		k := nm1.TrailingZeroBits()
		c = append(c, limbs(t, nn, n)...)
		c = append(c, limbs(t, rr, n)...)
		c = append(c, limbs(t, rm, n)...)
		c = append(c, limbs(t, new(big.Int).Rsh(nm1, k), n)...)
		c = append(c, mp, uint32(k))
	}
	for _, pr := range pairs {
		p = append(p, uint32(pr.cand))
		p = append(p, limbs(t, pr.x, n)...)
	}
	np := len(pairs)
	un, up, sl, rl := uint32(n), uint32(np), uint32(5*n+1), uint32(4*n+2)
	bufs := [][]uint32{fill(np, sentinel), p, c, fill(np*(5*n+1), sentinel)}
	gx := roundUp(np)
	work := func(tx, ty uint32) bool { return tx < up && ty == 0 }
	res := launch(t, gx, 2, bufs, work, func(b [][]uint32, tx, ty uint32) {
		MillerRabin(tx, ty, b[0], b[1], b[2], b[3], un, up)
	})
	if !equalBufs(res[1:3], bufs[1:3]) {
		t.Fatalf("MillerRabin changed its records")
	}
	if np*n*n <= 256 {
		checkFootprint(t, "MillerRabin", gx, 2, bufs, []uint32{un, up}, work, func(tx, ty uint32) (rd, wr [][]uint32) {
			sc := span(tx*sl, sl)
			ci := uint32(pairs[tx].cand)
			return [][]uint32{nil, span(tx*(un+1), un+1), span(ci*rl, rl), sc}, [][]uint32{{tx}, nil, nil, sc}
		}, res)
	}
	verdicts := make([]bool, np)
	for i, pr := range pairs {
		if res[0][i] > 1 {
			t.Fatalf("verdict %#x", res[0][i])
		}
		verdicts[i] = res[0][i] == 1
		if want := mrRound(cands[pr.cand], pr.x); verdicts[i] != want {
			t.Fatalf("n=%d: N=%v base %v: got %v, want %v", n, cands[pr.cand], pr.x, verdicts[i], want)
		}
	}
	return verdicts
}

func parse(s string) *big.Int {
	v, ok := new(big.Int).SetString(s, 10)
	if !ok {
		panic(s)
	}
	return v
}

var smallBases = []int64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}

// Strong pseudoprimes to every base in smallBases[:bases].
var strongPseudoprimes = []struct {
	n     string
	bases int
}{
	{"2047", 1},
	{"1194649", 1}, // 1093^2
	{"1373653", 2},
	{"25326001", 3},
	{"3215031751", 4},
	{"2152302898747", 5},
	{"3474749660383", 6},
	{"341550071728321", 7},
	{"3825123056546413051", 9},
	{"318665857834031151167461", 12},
	{"3317044064679887385961981", 13},
}

func TestMillerRabin(t *testing.T) {
	r := rand.New(rand.NewPCG(7, 8))
	pow2 := func(k uint) *big.Int { return new(big.Int).Lsh(big.NewInt(1), k) }
	m1 := func(v *big.Int) *big.Int { return v.Sub(v, big.NewInt(1)) }
	randPrime := func(bits int) *big.Int {
		for {
			v := randBits(r, bits)
			v.SetBit(v, bits-1, 1).SetBit(v, 0, 1)
			if v.ProbablyPrime(20) {
				return v
			}
		}
	}
	// A prime q·2^100 + 1, so k = 100.
	bigK := randBits(r, 150)
	bigK.SetBit(bigK, 149, 1).SetBit(bigK, 0, 1)
	for {
		v := new(big.Int).Lsh(bigK, 100)
		if v.Add(v, big.NewInt(1)).ProbablyPrime(20) {
			bigK = v
			break
		}
		bigK.Add(bigK, big.NewInt(2))
	}

	primes := []*big.Int{
		big.NewInt(3), big.NewInt(5), big.NewInt(7), big.NewInt(13), big.NewInt(97), big.NewInt(65537),
		m1(pow2(31)), big.NewInt(4294967291), big.NewInt(3221225473), // 3·2^30+1
		m1(pow2(61)), parse("18446744073709551557"), // 2^64-59
		parse("18446744069414584321"), // 2^64-2^32+1
		m1(pow2(89)), m1(pow2(127)), m1(pow2(521)),
		randPrime(96), randPrime(256), randPrime(512), randPrime(1024), bigK,
	}
	composites := []*big.Int{
		big.NewInt(9), big.NewInt(15), big.NewInt(21), big.NewInt(25), big.NewInt(561), big.NewInt(1105),
		big.NewInt(41041), m1(pow2(32)), new(big.Int).Add(pow2(32), big.NewInt(1)), m1(pow2(64)),
		new(big.Int).Mul(randPrime(48), randPrime(48)), new(big.Int).Mul(randPrime(128), randPrime(128)),
		new(big.Int).Mul(randPrime(512), randPrime(512)),
	}
	var psps []*big.Int
	for _, sp := range strongPseudoprimes {
		psps = append(psps, parse(sp.n))
	}
	for _, v := range primes {
		if !v.ProbablyPrime(20) {
			t.Fatalf("%v is not prime", v)
		}
	}
	for _, v := range append(composites, psps...) {
		if v.ProbablyPrime(20) {
			t.Fatalf("%v is prime", v)
		}
	}

	// Launches by limb count; smaller candidates also run padded to more
	// limbs.
	type kind int
	const (
		prime kind = iota
		composite
		psp
	)
	type cand struct {
		v    *big.Int
		kind kind
		psp  int
	}
	var all []cand
	for _, v := range primes {
		all = append(all, cand{v, prime, 0})
	}
	for _, v := range composites {
		all = append(all, cand{v, composite, 0})
	}
	for i, v := range psps {
		all = append(all, cand{v, psp, strongPseudoprimes[i].bases})
	}
	for _, n := range []int{1, 2, 3, 4, 8, 17, 32} {
		var cands []*big.Int
		var info []cand
		var pairs []mrPair
		for _, cd := range all {
			if nl := (cd.v.BitLen() + 31) / 32; nl > n || n > 4 && nl <= n/2 {
				continue
			}
			ci := len(cands)
			cands, info = append(cands, cd.v), append(info, cd)
			nm1 := new(big.Int).Sub(cd.v, big.NewInt(1))
			var bases []*big.Int
			for _, b := range smallBases {
				bases = append(bases, big.NewInt(b))
			}
			bases = append(bases, big.NewInt(0), big.NewInt(1), nm1, new(big.Int).Sub(nm1, big.NewInt(1)))
			if cd.v.Cmp(big.NewInt(5)) > 0 {
				bases = append(bases, new(big.Int).Add(randBelow(r, new(big.Int).Sub(cd.v, big.NewInt(3))), big.NewInt(2)))
			}
			if n >= 17 {
				bases = []*big.Int{big.NewInt(2), nm1, bases[len(bases)-1]}
			}
			seen := map[string]bool{}
			for _, b := range bases {
				if b.Sign() >= 0 && b.Cmp(cd.v) < 0 && !seen[b.String()] {
					seen[b.String()] = true
					pairs = append(pairs, mrPair{ci, b})
				}
			}
		}
		r.Shuffle(len(pairs), func(i, j int) { pairs[i], pairs[j] = pairs[j], pairs[i] })
		verdicts := checkMillerRabin(t, n, cands, pairs)

		// Known answers.
		witnessed := make([]bool, len(cands))
		for i, pr := range pairs {
			cd, x := info[pr.cand], pr.x.Int64()
			switch {
			case cd.kind == prime && pr.x.Sign() > 0 && !verdicts[i]:
				t.Errorf("prime %v rejected with base %v", cd.v, pr.x)
			case cd.kind == psp && pr.x.IsInt64() && x >= 2 && x <= smallBases[cd.psp-1] && !verdicts[i]:
				t.Errorf("strong pseudoprime %v rejected with base %v", cd.v, pr.x)
			case cd.kind == composite && pr.x.Cmp(big.NewInt(2)) == 0 && cd.v.Cmp(big.NewInt(2047)) < 0 && verdicts[i]:
				t.Errorf("composite %v below 2047 accepted with base 2", cd.v)
			}
			if !verdicts[i] {
				witnessed[pr.cand] = true
			}
		}
		for i, cd := range info {
			if cd.kind != prime && !witnessed[i] {
				t.Errorf("composite %v (n=%d) has no witness among its bases", cd.v, n)
			}
		}
	}

	// A small launch that also runs the footprint check, with shared
	// candidates, k = 1 and k = 16.
	checkMillerRabin(t, 1, []*big.Int{big.NewInt(65537), big.NewInt(3), big.NewInt(2047), big.NewInt(561)},
		[]mrPair{{0, big.NewInt(3)}, {1, big.NewInt(2)}, {2, big.NewInt(2)}, {2, big.NewInt(3)}, {3, big.NewInt(2)}, {0, big.NewInt(65536)}, {3, big.NewInt(1)}})
	checkMillerRabin(t, 2, []*big.Int{parse("18446744069414584321"), big.NewInt(7)},
		[]mrPair{{1, big.NewInt(6)}, {0, big.NewInt(7)}, {0, parse("18446744069414584320")}})
}
