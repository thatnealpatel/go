// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package kernels

// Conventions shared by every kernel contract in this package.
//
// A kernel is one exported func(tx, ty uint32, buffers []uint32...,
// scalars uint32...). Its body is the work of one thread. A launch with
// block (bx, 1, 1) and grid (gx, gy, 1) runs the body for every
// tx < gx*bx (tx = %ctaid.x*%ntid.x + %tid.x) and ty < gy (ty =
// %ctaid.y), in no particular order and concurrently. Buffers hold
// little-endian 32-bit limbs. Each contract below states the minimum
// buffer lengths; every length must be less than 2^32, so no index
// computation wraps. Threads outside a kernel's work range access no
// buffer cell. Within one launch, distinct threads write disjoint cells,
// and no thread reads a cell another thread writes, so any execution
// order gives the same result. Buffers passed to one launch must not
// overlap unless a contract says otherwise.
//
// launch below runs a whole launch in several orders and concurrently and
// checks the results agree; checkFootprint (subset_test.go) records each
// thread's cell footprint and checks the disjointness directly.

import (
	"math/big"
	"math/rand/v2"
	"slices"
	"sync"
	"testing"
)

// limbs returns x as exactly n little-endian 32-bit limbs.
func limbs(t testing.TB, x *big.Int, n int) []uint32 {
	t.Helper()
	if x.Sign() < 0 || x.BitLen() > 32*n {
		t.Fatalf("%v does not fit in %d limbs", x, n)
	}
	z := make([]uint32, n)
	v := new(big.Int).Set(x)
	m := big.NewInt(1<<32 - 1)
	for i := range z {
		z[i] = uint32(new(big.Int).And(v, m).Uint64())
		v.Rsh(v, 32)
	}
	return z
}

// value decodes little-endian 32-bit limbs.
func value(z []uint32) *big.Int {
	v := new(big.Int)
	for i := len(z) - 1; i >= 0; i-- {
		v.Lsh(v, 32).Or(v, big.NewInt(int64(z[i])))
	}
	return v
}

// montParams returns m' = -m^-1 mod 2^32, R^2 mod m and R mod m for
// R = 2^(32n) and odd m.
func montParams(m *big.Int, n int) (mp uint32, rr, r *big.Int) {
	w := new(big.Int).Lsh(big.NewInt(1), 32)
	inv := new(big.Int).ModInverse(new(big.Int).Mod(m, w), w)
	mp = uint32(new(big.Int).Sub(w, inv).Uint64())
	r = new(big.Int).Lsh(big.NewInt(1), uint(32*n))
	rr = new(big.Int).Mul(r, r)
	rr.Mod(rr, m)
	r.Mod(r, m)
	return mp, rr, r
}

// allOnes returns 2^bits - 1.
func allOnes(bits int) *big.Int {
	v := new(big.Int).Lsh(big.NewInt(1), uint(bits))
	return v.Sub(v, big.NewInt(1))
}

// randBits returns a uniform value of at most bits bits.
func randBits(r *rand.Rand, bits int) *big.Int {
	v := new(big.Int)
	for i := 0; i < bits; i += 32 {
		v.Lsh(v, 32).Or(v, big.NewInt(int64(r.Uint32())))
	}
	return v.And(v, allOnes(bits))
}

// randBelow returns a uniform value in [0, m).
func randBelow(r *rand.Rand, m *big.Int) *big.Int {
	for {
		v := randBits(r, m.BitLen())
		if v.Cmp(m) < 0 {
			return v
		}
	}
}

// roundUp returns the thread count of a grid of blocks of 32 threads
// covering n threads with at least one extra thread beyond the work.
func roundUp(n int) uint32 {
	return uint32((n/32 + 1) * 32)
}

func cloneBufs(bufs [][]uint32) [][]uint32 {
	c := make([][]uint32, len(bufs))
	for i, b := range bufs {
		c[i] = slices.Clone(b)
	}
	return c
}

func equalBufs(a, b [][]uint32) bool {
	return slices.EqualFunc(a, b, slices.Equal)
}

// maxGoroutines bounds the goroutines of one concurrent run: the race
// detector supports at most 8128 live goroutines.
const maxGoroutines = 4096

// launch runs body for every thread (tx, ty), tx < gx, ty < gy, of one
// launch, each time on a fresh copy of bufs: in row-major order, in three
// shuffled orders (fixed seeds) and concurrently. All runs must leave
// identical buffers, which launch returns. The concurrent run starts one
// goroutine per thread when the launch has at most maxGoroutines threads,
// so the race detector sees every pair of threads; larger launches are
// spread over maxGoroutines goroutines. The threads for which work
// reports false are also run alone on a fresh copy and must leave every
// buffer unchanged.
func launch(t *testing.T, gx, gy uint32, bufs [][]uint32, work func(tx, ty uint32) bool, body func(b [][]uint32, tx, ty uint32)) [][]uint32 {
	t.Helper()
	var all, idle [][2]uint32
	for ty := range gy {
		for tx := range gx {
			all = append(all, [2]uint32{tx, ty})
			if !work(tx, ty) {
				idle = append(idle, [2]uint32{tx, ty})
			}
		}
	}
	run := func(order [][2]uint32) [][]uint32 {
		b := cloneBufs(bufs)
		for _, th := range order {
			body(b, th[0], th[1])
		}
		return b
	}

	if len(idle) == 0 {
		t.Fatalf("launch %dx%d has no thread outside the work range", gx, gy)
	}
	if got := run(idle); !equalBufs(got, bufs) {
		t.Fatalf("threads outside the work range changed a buffer")
	}

	want := run(all)
	for seed := range uint64(3) {
		order := slices.Clone(all)
		r := rand.New(rand.NewPCG(seed, 0x6b65726e))
		r.Shuffle(len(order), func(i, j int) { order[i], order[j] = order[j], order[i] })
		if got := run(order); !equalBufs(got, want) {
			t.Fatalf("shuffled order (seed %d) changed the result", seed)
		}
	}

	b := cloneBufs(bufs)
	g := min(len(all), maxGoroutines)
	start := make(chan struct{})
	var wg sync.WaitGroup
	for k := range g {
		wg.Go(func() {
			<-start
			for i := k; i < len(all); i += g {
				body(b, all[i][0], all[i][1])
			}
		})
	}
	close(start)
	wg.Wait()
	if !equalBufs(b, want) {
		t.Fatalf("concurrent run changed the result")
	}
	return want
}
