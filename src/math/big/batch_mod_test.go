// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package big

import (
	"fmt"
	"math/rand"
	"slices"
	"testing"
)

// TestModGCD checks the gcd and inverse functions of the inversion trees
// (natEuclid, which the device tree runs inside its session, and
// modGCDInt) against GCD and ModInverse.
func TestModGCD(t *testing.T) {
	r := rand.New(rand.NewSource(31))
	stk := getStack()
	defer stk.free()
	for _, m := range []*Int{NewInt(2), NewInt(3), NewInt(15), NewInt(1 << 40), NewInt(3 * 5 * 7 * 1000003),
		new(Int).Sub(new(Int).Lsh(intOne, 256), intOne), benchBits(r, 2048), new(Int).Exp(NewInt(101), NewInt(30), nil)} {
		as := []*Int{new(Int), NewInt(1), new(Int).Sub(m, intOne)}
		for range 20 {
			as = append(as, new(Int).Rand(r, m))
		}
		for _, a := range as {
			wantG := new(Int).GCD(nil, nil, a, m)
			wantX := new(Int).ModInverse(a, m)
			for _, f := range []struct {
				name string
				gcd  modGCD
			}{{"natEuclid", natEuclid}, {"modGCDInt", modGCDInt}} {
				g, x := f.gcd(stk, a.abs, m.abs, true)
				if (&Int{abs: g}).Cmp(wantG) != 0 || (x == nil) != (wantX == nil) || x != nil && (&Int{abs: x}).Cmp(wantX) != 0 {
					t.Errorf("%s(%v, %v) = %v, %v; want %v, %v", f.name, a, m, g, x, wantG, wantX)
				}
				if g2, x2 := f.gcd(stk, a.abs, m.abs, false); g2.cmp(g) != 0 || x2 != nil {
					t.Errorf("%s(%v, %v, false) = %v, %v", f.name, a, m, g2, x2)
				}
			}
		}
	}
}

// TestModInverseTreeIsolation checks the failure isolation of the CPU
// inversion tree (modTree.unitSeeds, shared with the device tree) against
// independent ModInverse calls: random mixes of units, zeros and non-units,
// all units and all non-units, for every tree size up to 40 and some larger
// ones, under prime, prime power, odd and even composite moduli.
func TestModInverseTreeIsolation(t *testing.T) {
	r := rand.New(rand.NewSource(33))
	p127 := new(Int).Sub(new(Int).Lsh(intOne, 127), intOne)
	for _, c := range []struct {
		name    string
		n       *Int
		factors []int64
	}{
		{"prime", NewInt(1000003), []int64{1000003}},
		{"p127", p127, []int64{}},
		{"prime power", new(Int).Exp(NewInt(7), NewInt(40), nil), []int64{7}},
		{"odd composite", new(Int).Mul(NewInt(3*5*65521), p127), []int64{3, 5, 65521}},
		{"even composite", new(Int).Mul(NewInt(2*3*1000003), p127), []int64{2, 3, 1000003}},
		{"power of two", new(Int).Lsh(intOne, 130), []int64{2}},
	} {
		nonunit := func() *Int {
			if len(c.factors) == 0 {
				return new(Int).Mul(c.n, NewInt(r.Int63n(5)+1))
			}
			f := NewInt(c.factors[r.Intn(len(c.factors))])
			return new(Int).Mul(f, new(Int).Rand(r, c.n))
		}
		var sizes []int
		for k := 1; k <= 40; k++ {
			sizes = append(sizes, k)
		}
		sizes = append(sizes, 63, 64, 65, 300)
		for _, size := range sizes {
			for mix := range 3 { // random, all units, all non-units
				g := make([]*Int, size)
				for i := range g {
					switch k := r.Intn(8); {
					case mix == 2 || mix == 0 && k == 0:
						g[i] = nonunit()
					case mix == 0 && k == 1:
						g[i] = new(Int)
					case mix == 0 && k == 2:
						g[i] = new(Int).Neg(nonunit())
					default:
						for g[i] == nil || new(Int).GCD(nil, nil, g[i], c.n).Cmp(intOne) != 0 {
							g[i] = new(Int).Sub(new(Int).Rand(r, new(Int).Lsh(c.n, 1)), c.n) // negative or unreduced too
						}
					}
				}
				cg := cloneInts(g)
				want := make([]*Int, size)
				wantOK := make([]bool, size)
				for i := range g {
					want[i] = NewInt(-12345)
					if wantOK[i] = want[i].ModInverse(cg[i], c.n) != nil; !wantOK[i] {
						want[i] = NewInt(-12345)
					}
				}
				for _, f := range []struct {
					name string
					f    func(z, g []*Int, n *Int) []bool
				}{{"cpubatch", modInverseBatchCPU}, {"modInverseBatch", modInverseBatch}} {
					z := sentinels(size)
					name := fmt.Sprintf("%s %s size=%d mix=%d", f.name, c.name, size, mix)
					if ok := f.f(z, g, c.n); !slices.Equal(ok, wantOK) {
						t.Errorf("%s: ok = %v; want %v", name, ok, wantOK)
					}
					checkInts(t, name, z, want)
					checkInts(t, name+" inputs", g, cg)
				}
			}
		}
	}
}
