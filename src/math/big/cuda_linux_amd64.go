// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// CUDA driver bindings and context lifecycle adapted from hellojensen;
// see LICENSE.hellojensen.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

import "C"

import (
	"errors"
	"fmt"
	"runtime"
	"runtime/cgo"
	"sync"
	"sync/atomic"
	"syscall"
	"unsafe"
)

//cgo:dynload cudaDriver
//cgo:func cudaDriver.init cuInit
//cgo:func cudaDriver.deviceGet cuDeviceGet
//cgo:func cudaDriver.deviceGetName cuDeviceGetName
//cgo:func cudaDriver.ctxGetCurrent cuCtxGetCurrent
//cgo:func cudaDriver.ctxCreate cuCtxCreate_v2
//cgo:func cudaDriver.ctxDestroy cuCtxDestroy_v2
//cgo:func cudaDriver.moduleLoadData cuModuleLoadData
//cgo:func cudaDriver.moduleGetFunction cuModuleGetFunction
//cgo:func cudaDriver.memAlloc cuMemAlloc_v2
//cgo:func cudaDriver.memFree cuMemFree_v2
//cgo:func cudaDriver.memcpyHtoD cuMemcpyHtoD_v2
//cgo:func cudaDriver.memcpyDtoH cuMemcpyDtoH_v2
//cgo:func cudaDriver.launchKernel cuLaunchKernel
//cgo:func cudaDriver.ctxSynchronize cuCtxSynchronize

type cudaDriver struct{ cgo.Library }

// cgo.Open keeps libraries open for the life of the process.
var openCUDADriver = sync.OnceValues(func() (*cudaDriver, error) {
	return cgo.Open[cudaDriver]("libcuda.so.1")
})

func (*cudaDriver) init(flags uint32) int32
func (*cudaDriver) deviceGet(device *int32, ordinal int32) int32
func (*cudaDriver) deviceGetName(name *byte, len int32, device int32) int32
func (*cudaDriver) ctxGetCurrent(ctx *uintptr) int32
func (*cudaDriver) ctxCreate(ctx *uintptr, flags uint32, device int32) int32
func (*cudaDriver) ctxDestroy(ctx uintptr) int32
func (*cudaDriver) moduleLoadData(module *uintptr, image *byte) int32
func (*cudaDriver) moduleGetFunction(fn *uintptr, module uintptr, name *byte) int32
func (*cudaDriver) memAlloc(ptr *uint64, size uint64) int32
func (*cudaDriver) memFree(ptr uint64) int32
func (*cudaDriver) memcpyHtoD(dst uint64, src *uint32, size uint64) int32
func (*cudaDriver) memcpyDtoH(dst *uint32, src uint64, size uint64) int32
func (*cudaDriver) launchKernel(fn uintptr, gx, gy, gz, bx, by, bz, shared uint32, stream uintptr, params, extra *unsafe.Pointer) int32
func (*cudaDriver) ctxSynchronize() int32

func cudaCheck(call string, code int32) error {
	if code != 0 {
		return fmt.Errorf("%s: CUresult %d", call, code)
	}
	return nil
}

var (
	errCUDAContextInUse   = errors.New("math/big: CUDA worker thread already has a current context")
	errCUDASessionClosed  = errors.New("math/big: CUDA session is closed")
	errCUDASessionStopped = errors.New("math/big: CUDA session stopped after a driver error")
	errCUDAReentrant      = errors.New("math/big: CUDA route used from a CUDA session's thread")
)

// newContext creates a private context on device 0 and makes it current
// on the calling goroutine's thread, which it locks. It refuses a thread
// that already has a current context, which belongs to someone else.
// If context creation fails, the thread stays locked: the driver may have
// left state on it, so the goroutine must exit locked to retire the thread.
func (d *cudaDriver) newContext() (uintptr, error) {
	if err := cudaCheck("cuInit", d.init(0)); err != nil {
		return 0, err
	}
	var device int32
	if err := cudaCheck("cuDeviceGet(0)", d.deviceGet(&device, 0)); err != nil {
		return 0, err
	}

	runtime.LockOSThread()
	var ctx uintptr
	if err := cudaCheck("cuCtxGetCurrent", d.ctxGetCurrent(&ctx)); err != nil {
		runtime.UnlockOSThread()
		return 0, err
	}
	if ctx != 0 {
		runtime.UnlockOSThread()
		return 0, errCUDAContextInUse
	}
	if err := cudaCheck("cuCtxCreate_v2", d.ctxCreate(&ctx, 0, device)); err != nil {
		return 0, err
	}
	return ctx, nil
}

// destroyContext destroys a context made by newContext on this thread.
// The context owns its modules and all cuMemAlloc allocations, including
// after partial setup, and destroying it pops it from the thread. Only on
// success is the thread unlocked; otherwise the goroutine must exit
// locked, so that no other Go code can inherit the failed context.
func (d *cudaDriver) destroyContext(ctx uintptr) error {
	if err := cudaCheck("cuCtxDestroy_v2", d.ctxDestroy(ctx)); err != nil {
		return err
	}
	runtime.UnlockOSThread()
	return nil
}

// A cudaSession is a private CUDA context owned by a worker goroutine
// locked to its OS thread. Device work runs on that thread through run;
// close destroys the context and releases the thread.
//
// Sessions have two lifetimes. Routes call cudaRun, which uses the warm
// session if a harness holds one (cudaWarm), and otherwise opens a cold
// session for the call or batch and closes it afterwards.
type cudaSession struct {
	mu     sync.Mutex // serializes run and close
	closed bool
	work   chan func()
	done   chan error // the result of destroying the context
	w      cudaWorker
}

// cudaWarm is the session that a test or benchmark harness holds open
// (see the cuda-tagged tests); routes use it while it is set. Production
// code never sets it: by default each call uses a cold session.
var cudaWarm atomic.Pointer[cudaSession]

// cudaWorkerThreads holds the thread IDs of the session workers. A worker
// is locked to its thread while it has a context, so a thread ID in this
// set identifies code running inside a function passed to cudaRun.
var cudaWorkerThreads sync.Map // int -> struct{}

// cudaRun runs f on a device session: the warm one if it is held, or else
// a cold one that is closed, destroying its context, before cudaRun
// returns. Any error, including a cleanup failure, is reported: the caller
// must then discard device results and use the CPU.
//
// Arithmetic done by f itself must stay on the CPU: a route reached from
// f would wait for the warm session that is running f, or open a second
// context for one small operation. cudaRun reports errCUDAReentrant
// instead.
func cudaRun(f func(*cudaWorker) error) error {
	if _, ok := cudaWorkerThreads.Load(syscall.Gettid()); ok {
		return errCUDAReentrant
	}
	if s := cudaWarm.Load(); s != nil {
		return s.run(f)
	}
	s, err := openCUDASession()
	if err != nil {
		return err
	}
	return errors.Join(s.run(f), s.close())
}

// openCUDASession starts a session's worker and creates its context.
func openCUDASession() (*cudaSession, error) {
	d, err := openCUDADriver()
	if err != nil {
		return nil, fmt.Errorf("open libcuda.so.1: %w", err)
	}
	s := &cudaSession{work: make(chan func()), done: make(chan error, 1)}
	s.w.d = d
	started := make(chan error, 1)
	// A separate goroutine keeps context operations off the caller's
	// (possibly locked) thread, and lets us retire the worker's thread if
	// CUDA cleanup fails.
	go s.serve(started)
	if err := <-started; err != nil {
		return nil, err
	}
	return s, nil
}

func (s *cudaSession) serve(started chan<- error) {
	ctx, err := s.w.d.newContext()
	if err != nil {
		started <- err
		return
	}
	s.w.ctx = ctx
	// newContext locked this goroutine to its thread.
	tid := syscall.Gettid()
	cudaWorkerThreads.Store(tid, struct{}{})
	started <- nil
	for f := range s.work {
		f()
	}
	// destroyContext releases the thread to other goroutines.
	cudaWorkerThreads.Delete(tid)
	s.done <- s.w.d.destroyContext(ctx)
}

// run calls f with the session's worker on the session's thread. After a
// driver error the session refuses further work: on hardware, a fault can
// leave the context unusable until it is destroyed.
func (s *cudaSession) run(f func(*cudaWorker) error) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return errCUDASessionClosed
	}
	if s.w.err != nil {
		return fmt.Errorf("%w: %w", errCUDASessionStopped, s.w.err)
	}
	done := make(chan error, 1)
	s.work <- func() { done <- s.w.batch(f) }
	return <-done
}

// close destroys the session's context, with its modules and buffers.
func (s *cudaSession) close() error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return errCUDASessionClosed
	}
	s.closed = true
	close(s.work)
	return <-s.done
}

// A cudaWorker is a session's state on its thread. Only a function
// passed to cudaSession.run may use it. Each method checks lengths before
// calling the driver and wraps driver failures with cudaCheck.
type cudaWorker struct {
	d       *cudaDriver
	ctx     uintptr
	modules map[string]uintptr    // PTX image -> CUmodule, loaded once per session
	funcs   map[cudaEntry]uintptr // -> CUfunction
	bufs    []cudaBuffer          // device allocations, reused by later batches
	err     error                 // the first driver error
}

type cudaEntry struct{ image, name string }

// cudaMem is a device buffer of u32 words.
type cudaMem struct {
	ptr   uint64 // CUdeviceptr
	words int
}

type cudaBuffer struct {
	cudaMem
	used bool // by the current batch
}

// cudaRetainBytes bounds the device memory a session keeps between batches.
const cudaRetainBytes = 256 << 20

func (w *cudaWorker) check(call string, code int32) error {
	err := cudaCheck(call, code)
	if err != nil && w.err == nil {
		w.err = err
	}
	return err
}

func (w *cudaWorker) batch(f func(*cudaWorker) error) error {
	err := f(w)
	var kept int
	for _, b := range w.bufs {
		kept += 4 * b.words
	}
	// Trim to the budget, first the buffers this batch did not use.
	for _, onlyUnused := range []bool{true, false} {
		for i := 0; kept > cudaRetainBytes && w.err == nil && i < len(w.bufs); {
			b := w.bufs[i]
			if onlyUnused && b.used {
				i++
				continue
			}
			if e := w.check("cuMemFree_v2", w.d.memFree(b.ptr)); e != nil {
				return errors.Join(err, e)
			}
			kept -= 4 * b.words
			w.bufs = append(w.bufs[:i], w.bufs[i+1:]...)
		}
	}
	for i := range w.bufs {
		w.bufs[i].used = false
	}
	return err
}

// function returns the entry point name of the PTX module image, loading
// the module the first time the session needs it.
func (w *cudaWorker) function(image, name string) (uintptr, error) {
	key := cudaEntry{image, name}
	if fn, ok := w.funcs[key]; ok {
		return fn, nil
	}
	mod, ok := w.modules[image]
	if !ok {
		b := []byte(image + "\x00")
		if err := w.check("cuModuleLoadData", w.d.moduleLoadData(&mod, &b[0])); err != nil {
			return 0, err
		}
		if w.modules == nil {
			w.modules = make(map[string]uintptr)
			w.funcs = make(map[cudaEntry]uintptr)
		}
		w.modules[image] = mod
	}
	var fn uintptr
	entry := []byte(name + "\x00")
	if err := w.check("cuModuleGetFunction("+name+")", w.d.moduleGetFunction(&fn, mod, &entry[0])); err != nil {
		return 0, err
	}
	w.funcs[key] = fn
	return fn, nil
}

// alloc returns a device buffer of words u32 words, distinct from the
// other buffers of this batch. It reuses a free buffer of exactly that
// size, so that a simulated driver still checks the kernel's bounds.
// Device memory is not cleared.
func (w *cudaWorker) alloc(words int) (cudaMem, error) {
	if words <= 0 || words > 1<<40 {
		return cudaMem{}, fmt.Errorf("math/big: invalid CUDA buffer size of %d words", words)
	}
	for i := range w.bufs {
		if b := &w.bufs[i]; !b.used && b.words == words {
			b.used = true
			return b.cudaMem, nil
		}
	}
	var p uint64
	if err := w.check("cuMemAlloc_v2", w.d.memAlloc(&p, 4*uint64(words))); err != nil {
		return cudaMem{}, err
	}
	m := cudaMem{p, words}
	w.bufs = append(w.bufs, cudaBuffer{m, true})
	return m, nil
}

func (w *cudaWorker) copyIn(dst cudaMem, src []uint32) error {
	if len(src) == 0 || len(src) > dst.words {
		return fmt.Errorf("math/big: copying %d words into a %d-word CUDA buffer", len(src), dst.words)
	}
	return w.check("cuMemcpyHtoD_v2", w.d.memcpyHtoD(dst.ptr, &src[0], 4*uint64(len(src))))
}

func (w *cudaWorker) copyOut(dst []uint32, src cudaMem) error {
	if len(dst) == 0 || len(dst) > src.words {
		return fmt.Errorf("math/big: copying %d words from a %d-word CUDA buffer", len(dst), src.words)
	}
	return w.check("cuMemcpyDtoH_v2", w.d.memcpyDtoH(&dst[0], src.ptr, 4*uint64(len(dst))))
}

// A cudaArg is a kernel parameter: a device pointer (.param .u64) or a
// u32 scalar (.param .u32), in the kernel's parameter order.
type cudaArg struct{ v uint64 }

func cudaPtr(m cudaMem) cudaArg { return cudaArg{m.ptr} }
func cudaU32(v uint32) cudaArg  { return cudaArg{uint64(v)} }

// launch starts fn on a grid of grid blocks of block threads. Kernel
// failures may surface only at sync.
func (w *cudaWorker) launch(fn uintptr, grid, block [3]uint32, args ...cudaArg) error {
	// cuLaunchKernel copies the argument values during the call, reading
	// 4 bytes for a .u32 parameter (the low half on little-endian amd64)
	// and 8 for a .u64. The Go allocation holding those values must be
	// pinned while C can reach it through the parameter array.
	var params *unsafe.Pointer
	if len(args) > 0 {
		vals := make([]uint64, len(args))
		ptrs := make([]unsafe.Pointer, len(args))
		var pin runtime.Pinner
		pin.Pin(&vals[0])
		defer pin.Unpin()
		for i, a := range args {
			vals[i] = a.v
			ptrs[i] = unsafe.Pointer(&vals[i])
		}
		params = &ptrs[0]
	}
	return w.check("cuLaunchKernel", w.d.launchKernel(fn, grid[0], grid[1], grid[2], block[0], block[1], block[2], 0, 0, params, nil))
}

func (w *cudaWorker) sync() error {
	return w.check("cuCtxSynchronize", w.d.ctxSynchronize())
}

// A cudaRoute counts the results its device path computed and published
// to the caller. Hardware acceptance requires each claimed route to
// publish; a CPU fallback does not count. Count after publishing, outside
// the device work.
type cudaRoute struct {
	name      string
	published atomic.Uint64
}

func (r *cudaRoute) publish() { r.published.Add(1) }
