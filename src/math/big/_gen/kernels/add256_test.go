// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernels

import (
	"math/big"
	"math/rand/v2"
	"testing"
)

// Decode most significant limb first using an
// arbitrary-precision oracle.
func decode(words [8]uint32, carry uint32) *big.Int {
	s := new(big.Int).SetUint64(uint64(carry))
	for i := len(words) - 1; i >= 0; i-- {
		s.Lsh(s, 32).Or(s, new(big.Int).SetUint64(uint64(words[i])))
	}
	return s
}

func TestAdd(t *testing.T) {
	check := func(x, y [8]uint32) {
		t.Helper()
		z, carry := Add(x, y)
		want := new(big.Int).Add(decode(x, 0), decode(y, 0))
		if got := decode(z, carry); got.Cmp(want) != 0 {
			t.Fatalf("%x + %x: got %x, want %x", x, y, got, want)
		}
	}
	var x, y [8]uint32
	check(x, y)
	y[0] = 1
	for i := range x {
		x[i] = ^uint32(0)
		check(x, y)
	}
	r := rand.New(rand.NewPCG(0, 1))
	for range 1000 {
		for i := range x {
			x[i], y[i] = r.Uint32(), r.Uint32()
		}
		check(x, y)
	}
}
