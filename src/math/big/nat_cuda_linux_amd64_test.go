// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

import (
	"bytes"
	"errors"
	"fmt"
	"internal/testenv"
	"math/bits"
	"math/rand/v2"
	"os"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// TestMain selects the device lifetime for this test binary's tests and
// benchmarks. By default every device call opens and closes a cold
// session; with GGC_CUDA_WARM=1 the binary holds one warm session that the
// routes share, and closes it at the end.
func TestMain(m *testing.M) {
	os.Exit(cudaTestMain(m))
}

func cudaTestMain(m *testing.M) int {
	// The experimental routes are off in production code because no
	// crossover has been measured. The test binary turns them on, so that
	// tests and benchmarks reach the device, or its fallback without one.
	if os.Getenv("GGC_CUDA_ROUTES") != "0" {
		cudaMulEnabled = true
		cudaBatchEnabled = true
	}
	// GGC_CUDA_ADD=0 keeps four-word additions on the CPU. Benchmarks of
	// the other routes use it: at 256 bits their CPU stages (and the
	// serial and workers cases) would otherwise make a device call for
	// every four-word addition.
	if os.Getenv("GGC_CUDA_ADD") == "0" {
		cudaAddEnabled = false
	}
	// GGC_CUDA_MUL_BLOCK and GGC_CUDA_MOD_BLOCK set the threads per block
	// of the multiplication and modular launches, to compare geometries.
	for _, v := range []struct {
		env   string
		block *int
	}{{"GGC_CUDA_MUL_BLOCK", &cudaMulBlock}, {"GGC_CUDA_MOD_BLOCK", &cudaModBlock}} {
		s := os.Getenv(v.env)
		if s == "" {
			continue
		}
		n, err := strconv.Atoi(s)
		if err != nil || n < 32 || n > 1024 || n%32 != 0 {
			fmt.Fprintf(os.Stderr, "%s=%q: want a multiple of 32 from 32 to 1024\n", v.env, s)
			return 2
		}
		*v.block = n
	}
	// GGC_CUDA_EXP_KERNEL=montpow makes expBatch's device route run the
	// montpow kernel instead of montexp (the default).
	switch s := os.Getenv("GGC_CUDA_EXP_KERNEL"); s {
	case "", "montexp":
	case "montpow":
		cudaExpMontPow = true
	default:
		fmt.Fprintf(os.Stderr, "GGC_CUDA_EXP_KERNEL=%q: want montexp or montpow\n", s)
		return 2
	}
	if os.Getenv("GGC_CUDA_SIMULATOR") == "1" {
		// The simulator runs one PTX thread at a time, and MulCols does
		// quadratic work: cap the scalar route at the products that the
		// mul device tests make (2*cudaMulMinWords+8 Words), so that the
		// whole package runs on it in minutes.
		cudaMulMaxWords = 2*cudaMulMinWords + 8
		// A modular thread costs O(n^3) simulated steps for n limbs: a
		// full 256-bit exponentiation or Miller-Rabin round takes about
		// 10 ms, a 512-bit one 0.2 s and a 2048-bit one over the default
		// CUDASIM_MAX_STEPS. The modular device routes take at most 256
		// bits there; larger items stay on the CPU.
		expBatchMaxBits = 256
	}
	if os.Getenv("GGC_CUDA_WARM") != "1" {
		return m.Run()
	}
	s, err := openCUDASession()
	if err != nil {
		fmt.Fprintf(os.Stderr, "GGC_CUDA_WARM=1: cannot open a warm CUDA session: %v\n", err)
		if os.Getenv("GGC_REQUIRE_CUDA") == "1" {
			return 1
		}
		return m.Run()
	}
	cudaWarm.Store(s)
	code := m.Run()
	cudaWarm.Store(nil)
	if err := s.close(); err != nil {
		fmt.Fprintf(os.Stderr, "closing the warm CUDA session: %v\n", err)
		code = max(code, 1)
	}
	return code
}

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
	// Keep four-word additions on the CPU during a device test: the CPU
	// stages of the other routes make thousands of them, and each would
	// be a device call (with cold sessions, a context) of its own.
	// requireCUDAAdd turns the route back on for its own tests.
	if cudaAddEnabled {
		cudaAddEnabled = false
		t.Cleanup(func() { cudaAddEnabled = true })
	}
}

// requireCUDAAdd, called after requireCUDA, turns the four-word add route
// on for the test, or skips the test when the run turned the route off.
func requireCUDAAdd(t *testing.T) {
	t.Helper()
	if os.Getenv("GGC_CUDA_ADD") == "0" {
		t.Skip("GGC_CUDA_ADD=0")
	}
	cudaAddEnabled = true
}

// cudaSimulatorPrefix starts the device name reported by the simulated
// driver in _gen/cudasim.
const cudaSimulatorPrefix = "cudasim"

func cudaDeviceName() (string, error) {
	d, err := openCUDADriver()
	if err != nil {
		return "", err
	}
	if err := cudaCheck("cuInit", d.init(0)); err != nil {
		return "", err
	}
	var device int32
	if err := cudaCheck("cuDeviceGet(0)", d.deviceGet(&device, 0)); err != nil {
		return "", err
	}
	var name [256]byte
	if err := cudaCheck("cuDeviceGetName", d.deviceGetName(&name[0], int32(len(name)), device)); err != nil {
		return "", err
	}
	n, _, _ := bytes.Cut(name[:], []byte{0})
	return string(n), nil
}

// TestCUDADevice rejects the simulated driver unless the run declares it
// with GGC_CUDA_SIMULATOR=1 (_gen/test-sim.bash), so that a simulator run
// cannot pass for hardware acceptance.
func TestCUDADevice(t *testing.T) {
	requireCUDA(t)
	checkCUDADevice(t)
}

func checkCUDADevice(t *testing.T) {
	t.Helper()
	name, err := cudaDeviceName()
	if err != nil {
		t.Fatal(err)
	}
	sim := strings.HasPrefix(name, cudaSimulatorPrefix)
	if declared := os.Getenv("GGC_CUDA_SIMULATOR") == "1"; sim != declared {
		if sim {
			t.Fatalf("CUDA device 0 is %q: the simulated driver is loaded, not a GPU", name)
		}
		t.Fatalf("GGC_CUDA_SIMULATOR=1, but CUDA device 0 is %q", name)
	}
	lifetime := "cold sessions"
	if cudaWarm.Load() != nil {
		lifetime = "a warm session"
	}
	t.Logf("CUDA device 0: %q; routes use %s", name, lifetime)
}

// requirePublished fails t unless route r published exactly want device
// results while f ran. CPU fallbacks do not count.
func requirePublished(t *testing.T, r *cudaRoute, want uint64, f func()) {
	t.Helper()
	before := r.published.Load()
	f()
	if got := r.published.Load() - before; got != want {
		t.Fatalf("%s published %d device results; want %d", r.name, got, want)
	}
	t.Logf("%s published %d device results", r.name, want)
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

// TestCUDAIntAdd requires every eligible addition made through Int.Add,
// not a direct device call from a test, to publish a device sum.
func TestCUDAIntAdd(t *testing.T) {
	requireCUDA(t)
	requireCUDAAdd(t)
	// checkCUDAAddAliasing(t, n) makes 5n eligible additions.
	requirePublished(t, cudaAddRoute, uint64(len(cudaAddVectors)+5*4), func() {
		for _, v := range cudaAddVectors {
			var got Int
			got.Add(new(Int).SetBits(v.x[:]), new(Int).SetBits(v.y[:]))
			if want := nat(v.want[:]).norm(); !slices.Equal(got.Bits(), want) {
				t.Errorf("Int.Add(%#x, %#x) = %#x; want %#x", v.x, v.y, got.Bits(), want)
			}
		}
		checkCUDAAddAliasing(t, 4)
	})
}

// TestCUDAIntAddConcurrent adds on several goroutines, which share the
// warm session if one is held.
func TestCUDAIntAddConcurrent(t *testing.T) {
	requireCUDA(t)
	requireCUDAAdd(t)
	const goroutines, adds = 8, 16
	v := cudaAddVectors[3]
	want := nat(v.want[:]).norm()
	requirePublished(t, cudaAddRoute, goroutines*adds, func() {
		errc := make(chan error, goroutines)
		for range goroutines {
			go func() {
				x, y := new(Int).SetBits(v.x[:]), new(Int).SetBits(v.y[:])
				for range adds {
					if got := new(Int).Add(x, y); !slices.Equal(got.Bits(), want) {
						errc <- fmt.Errorf("Int.Add = %#x; want %#x", got.Bits(), want)
						return
					}
				}
				errc <- nil
			}()
		}
		for range goroutines {
			if err := <-errc; err != nil {
				t.Error(err)
			}
		}
	})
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
		cmd.Env = append(cmd.Environ(), child+"=1", "CUDA_VISIBLE_DEVICES=", "GGC_CUDA_WARM=")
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
	requirePublished(t, cudaAddRoute, 0, func() {
		if got := nat(nil).add(x[:], y[:]); !slices.Equal(got, v.want[:]) || x != v.x || y != v.y {
			t.Fatalf("fallback add(%#x, %#x) = %#x, inputs now %#x, %#x; want %#x", v.x, v.y, got, x, y, v.want)
		}
	})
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
	// A session never takes over a thread that has a current context.
	if c, err := d.newContext(); !errors.Is(err, errCUDAContextInUse) {
		t.Errorf("newContext on a thread with a current context = %#x, %v; want %v", c, err, errCUDAContextInUse)
	}
	var after uintptr
	check("cuCtxGetCurrent", d.ctxGetCurrent(&after))
	if after != ctx {
		t.Errorf("CUDA caller context changed: got %#x; want %#x", after, ctx)
	}
}

func TestCUDASession(t *testing.T) {
	requireCUDA(t)
	s, err := openCUDASession()
	if err != nil {
		t.Fatal(err)
	}
	var first cudaMem
	for i := range 2 {
		err := s.run(func(w *cudaWorker) error {
			for range 2 {
				if _, err := w.function(add256PTX, "add_limbs"); err != nil {
					return err
				}
			}
			if len(w.modules) != 1 {
				return fmt.Errorf("%d modules loaded; want 1", len(w.modules))
			}
			a, err := w.alloc(9)
			if err != nil {
				return err
			}
			b, err := w.alloc(9)
			if err != nil {
				return err
			}
			if a == b {
				return fmt.Errorf("alloc returned %#x twice in one batch", a.ptr)
			}
			if i == 0 {
				first = a
			} else if a != first {
				return fmt.Errorf("batch %d did not reuse buffer %#x", i, first.ptr)
			}
			if err := w.copyIn(a, make([]uint32, 10)); err == nil {
				return errors.New("copyIn overran its buffer")
			}
			return nil
		})
		if err != nil {
			t.Fatal(err)
		}
	}
	if err := s.close(); err != nil {
		t.Fatal(err)
	}
	if err := s.run(func(*cudaWorker) error { return nil }); !errors.Is(err, errCUDASessionClosed) {
		t.Fatalf("run after close = %v; want %v", err, errCUDASessionClosed)
	}
}

// TestCUDASessionFault checks that a kernel fault stops the session and
// that it still closes. Hardware need not fault on a small overrun, so it
// needs the simulated driver, which bounds-checks every access.
func TestCUDASessionFault(t *testing.T) {
	requireCUDA(t)
	if os.Getenv("GGC_CUDA_SIMULATOR") != "1" {
		t.Skip("needs the simulated driver (GGC_CUDA_SIMULATOR=1)")
	}
	s, err := openCUDASession()
	if err != nil {
		t.Fatal(err)
	}
	err = s.run(func(w *cudaWorker) error {
		fn, err := w.function(add256PTX, "add_limbs")
		if err != nil {
			return err
		}
		in, err := w.alloc(8)
		if err != nil {
			return err
		}
		out, err := w.alloc(8) // no room for the carry word
		if err != nil {
			return err
		}
		if err := w.copyIn(in, make([]uint32, 8)); err != nil {
			return err
		}
		one := [3]uint32{1, 1, 1}
		if err := w.launch(fn, one, one, cudaPtr(in), cudaPtr(in), cudaPtr(out)); err != nil {
			return err
		}
		return w.sync()
	})
	if err == nil {
		t.Fatal("add_limbs with a short output buffer did not fault")
	}
	if err := s.run(func(*cudaWorker) error { return nil }); !errors.Is(err, errCUDASessionStopped) {
		t.Fatalf("run after a fault = %v; want %v", err, errCUDASessionStopped)
	}
	if err := s.close(); err != nil {
		t.Fatal(err)
	}
}

// A route reached from inside a session must fall back to the CPU: with a
// warm session it would otherwise wait for the session that is running it.
func TestCUDASessionReentry(t *testing.T) {
	requireCUDA(t)
	requireCUDAAdd(t)
	x := new(Int).Lsh(NewInt(1), 256)
	x.Sub(x, NewInt(1)) // four Words: Int.Add would use the device
	want := new(Int).Lsh(x, 1)
	var nested error
	sum := new(Int)
	before := cudaAddRoute.published.Load()
	err := cudaRun(func(*cudaWorker) error {
		nested = cudaRun(func(*cudaWorker) error { return nil })
		sum.Add(x, x)
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if !errors.Is(nested, errCUDAReentrant) {
		t.Errorf("nested cudaRun = %v; want %v", nested, errCUDAReentrant)
	}
	if sum.Cmp(want) != 0 {
		t.Errorf("Int.Add inside a session = %x; want %x", sum, want)
	}
	if n := cudaAddRoute.published.Load() - before; n != 0 {
		t.Errorf("Int.Add inside a session published %d device sums; want 0", n)
	}
	// The thread is released with the session.
	if err := cudaRun(func(*cudaWorker) error { return nil }); err != nil {
		t.Errorf("cudaRun after the session = %v", err)
	}
}
