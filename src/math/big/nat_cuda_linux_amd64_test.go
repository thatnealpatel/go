// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build bigcuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

import (
	"internal/testenv"
	"math/bits"
	"math/rand/v2"
	"os"
	"runtime"
	"slices"
	"testing"
)

var cudaAddVectors = []struct {
	x, y [4]Word
	want [5]Word
}{
	// Carry from the low u32 to the high u32 of one Word.
	{[4]Word{0xffffffff, 8, 16, 32}, [4]Word{1, 2, 3, 4}, [5]Word{0x100000000, 10, 19, 36}},
	// Propagate the carry through seven u32 limbs.
	{[4]Word{_M, _M, _M, 0xffffffff}, [4]Word{1, 0, 0, 1}, [5]Word{0, 0, 0, 0x100000001}},
	// Carry out of the high u32 into the fifth Word.
	{[4]Word{_M, _M, _M, _M}, [4]Word{1, 0, 0, 1}, [5]Word{0, 0, 0, 1, 1}},
	{[4]Word{_M, _M, _M, _M}, [4]Word{_M, _M, _M, _M}, [5]Word{_M - 1, _M, _M, _M, 1}},
}

func requireCUDA(t *testing.T) {
	t.Helper()
	if os.Getenv("GGC_REQUIRE_CUDA") != "1" {
		t.Skip("set GGC_REQUIRE_CUDA=1 to require a CUDA device")
	}
}

func TestCUDADeviceAdd(t *testing.T) {
	requireCUDA(t)
	for _, v := range cudaAddVectors {
		got, err := add256CUDA(v.x, v.y)
		if err != nil {
			t.Fatal(err)
		}
		if got != v.want {
			t.Errorf("add256CUDA(%#x, %#x) = %#x; want %#x", v.x, v.y, got, v.want)
		}
	}
}

// Run -coverprofile with just this test to observe the success-only copy
// in nat.add executed by Int.Add, not by a direct device call from a test.
func TestCUDAIntAdd(t *testing.T) {
	requireCUDA(t)
	for _, v := range cudaAddVectors {
		var got Int
		got.Add(new(Int).SetBits(v.x[:]), new(Int).SetBits(v.y[:]))
		if want := nat(v.want[:]).norm(); !slices.Equal(got.Bits(), want) {
			t.Errorf("Int.Add(%#x, %#x) = %#x; want %#x", v.x, v.y, got.Bits(), want)
		}
	}
	checkCUDAAddAliasing(t, 4)
}

func TestCUDAIneligible(t *testing.T) {
	four := nat{_M, _M, _M, 1}
	short := nat{1}
	long := nat{1, 0, 0, 0, 1}
	for _, v := range []struct{ x, y, want nat }{
		{four, short, nat{0, 0, 0, 2}},
		{short, four, nat{0, 0, 0, 2}},
		{four, long, nat{0, 0, 0, 2, 1}},
		{long, four, nat{0, 0, 0, 2, 1}},
	} {
		x, y := slices.Clone(v.x), slices.Clone(v.y)
		if got := nat(nil).add(x, y); !slices.Equal(got, v.want) {
			t.Errorf("add(%#x, %#x) = %#x; want %#x", v.x, v.y, got, v.want)
		}
		if !slices.Equal(x, v.x) || !slices.Equal(y, v.y) {
			t.Errorf("add(%#x, %#x) changed its inputs to %#x, %#x", v.x, v.y, x, y)
		}
	}
}

func TestCUDAUnavailable(t *testing.T) {
	// Do not change the driver configuration in the test process: a CUDA
	// caller in that process may already have loaded and initialized it.
	const child = "GGC_TEST_CUDA_UNAVAILABLE"
	if os.Getenv(child) != "1" {
		exe, err := os.Executable()
		if err != nil {
			t.Fatal(err)
		}
		cmd := testenv.Command(t, exe, "-test.run=^TestCUDAUnavailable$")
		cmd.Env = append(cmd.Environ(), child+"=1", "CUDA_VISIBLE_DEVICES=")
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("CUDA-disabled child: %v\n%s", err, out)
		}
		return
	}

	v := cudaAddVectors[2]
	if _, err := add256CUDA(v.x, v.y); err == nil {
		t.Fatal("device add unexpectedly succeeded with CUDA_VISIBLE_DEVICES empty")
	}
	x, y := v.x, v.y
	if got := nat(nil).add(x[:], y[:]); !slices.Equal(got, v.want[:]) || x != v.x || y != v.y {
		t.Fatalf("fallback add(%#x, %#x) = %#x, inputs now %#x, %#x; want %#x", v.x, v.y, got, x, y, v.want)
	}
	// The fallback may add in place: z aliases x with room for the carry.
	// Check the result, the other input, and the backing array beyond the result.
	backing := [6]Word{_M, _M, _M, _M, 42, 99}
	z := nat(backing[:4])
	if got := z.add(z, y[:]); !slices.Equal(got, v.want[:]) || y != v.y || backing[5] != 99 {
		t.Fatalf("aliased fallback add = %#x, y = %#x, backing = %#x; want %#x", got, y, backing, v.want)
	}
	checkCUDAAddAliasing(t, 32)
}

func checkCUDAAddAliasing(t *testing.T, n int) {
	t.Helper()
	r := rand.New(rand.NewPCG(1, 2))
	for i := range n {
		var a, b [4]Word
		for j := range a {
			a[j], b[j] = Word(r.Uint64()), Word(r.Uint64())
		}
		a[3] |= 1
		b[3] |= 1
		for alias := range 5 {
			// Leave capacity for a carry so in-place adds can reuse storage.
			x := &Int{neg: i%2 != 0, abs: append(make(nat, 0, 5), a[:]...)}
			y := &Int{neg: x.neg, abs: append(make(nat, 0, 5), b[:]...)}
			z := new(Int)
			switch alias {
			case 1:
				z = x
			case 2:
				z = y
			case 3:
				y = x
			case 4:
				y, z = x, x
			}
			wantNeg := x.neg
			var want [5]Word
			var carry uint64
			for j := range a {
				var word uint64
				word, carry = bits.Add64(uint64(x.abs[j]), uint64(y.abs[j]), carry)
				want[j] = Word(word)
			}
			want[4] = Word(carry)
			if got := z.Add(x, y); got != z || z.neg != wantNeg || !slices.Equal(z.abs, nat(want[:]).norm()) {
				t.Fatalf("case %d alias %d: Add(%#x, %#x) = (neg=%t, %#x); want (neg=%t, %#x)", i, alias, a, b, z.neg, z.abs, wantNeg, want)
			}
			if x != z && (x.neg != wantNeg || !slices.Equal(x.abs, a[:])) ||
				y != x && y != z && (y.neg != wantNeg || !slices.Equal(y.abs, b[:])) {
				t.Fatalf("case %d alias %d: Add changed an unaliased input", i, alias)
			}
		}
	}
}

func TestCUDAExistingContext(t *testing.T) {
	requireCUDA(t)
	d, err := openCUDADriver()
	if err != nil {
		t.Fatal(err)
	}
	check := func(call string, code int32) {
		t.Helper()
		if err := cudaCheck(call, code); err != nil {
			t.Fatal(err)
		}
	}
	check("cuInit", d.init(0))
	var device int32
	check("cuDeviceGet", d.deviceGet(&device, 0))
	runtime.LockOSThread()
	var ctx uintptr
	check("cuCtxCreate_v2", d.ctxCreate(&ctx, 0, device))
	defer func() {
		check("cuCtxDestroy_v2", d.ctxDestroy(ctx))
		runtime.UnlockOSThread()
	}()

	v := cudaAddVectors[2]
	got, err := add256CUDA(v.x, v.y)
	if err != nil || got != v.want {
		t.Errorf("add256CUDA with a caller context = %#x, %v; want %#x", got, err, v.want)
	}
	var after uintptr
	check("cuCtxGetCurrent", d.ctxGetCurrent(&after))
	if after != ctx {
		t.Errorf("CUDA caller context changed: got %#x; want %#x", after, ctx)
	}
}
