// CUDA driver bindings adapted from hellojensen; see LICENSE.hellojensen.

//go:build bigcuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

import "C"

import (
	_ "embed"
	"errors"
	"fmt"
	"runtime"
	"runtime/cgo"
	"sync"
	"unsafe"
)

//go:embed add256.ptx
var add256PTX string

//cgo:dynload cudaDriver
//cgo:func cudaDriver.init cuInit
//cgo:func cudaDriver.deviceGet cuDeviceGet
//cgo:func cudaDriver.ctxGetCurrent cuCtxGetCurrent
//cgo:func cudaDriver.ctxCreate cuCtxCreate_v2
//cgo:func cudaDriver.ctxDestroy cuCtxDestroy_v2
//cgo:func cudaDriver.moduleLoadData cuModuleLoadData
//cgo:func cudaDriver.moduleGetFunction cuModuleGetFunction
//cgo:func cudaDriver.memAlloc cuMemAlloc_v2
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
func (*cudaDriver) ctxGetCurrent(ctx *uintptr) int32
func (*cudaDriver) ctxCreate(ctx *uintptr, flags uint32, device int32) int32
func (*cudaDriver) ctxDestroy(ctx uintptr) int32
func (*cudaDriver) moduleLoadData(module *uintptr, image *byte) int32
func (*cudaDriver) moduleGetFunction(fn *uintptr, module uintptr, name *byte) int32
func (*cudaDriver) memAlloc(ptr *uint64, size uint64) int32
func (*cudaDriver) memcpyHtoD(dst uint64, src *uint32, size uint64) int32
func (*cudaDriver) memcpyDtoH(dst *uint32, src uint64, size uint64) int32
func (*cudaDriver) launchKernel(fn uintptr, gx, gy, gz, bx, by, bz, shared uint32, stream uintptr, params, extra *unsafe.Pointer) int32
func (*cudaDriver) ctxSynchronize() int32

// add attempts the addition of two four-word operands on CUDA and uses
// the CPU for other sizes and on any device error. Do not touch z until
// the device operation (including context cleanup) has succeeded: z may alias
// either input, which the CPU still needs if the device fails.
func (z nat) add(x, y nat) nat {
	if len(x) != 4 || len(y) != 4 {
		return z.addCPU(x, y)
	}
	sum, err := add256CUDA([4]Word(x), [4]Word(y))
	if err != nil {
		return z.addCPU(x, y)
	}
	z = z.make(len(sum))
	copy(z, sum[:])
	return z.norm()
}

// add256CUDA performs the addition on device 0 or reports an error. It never
// falls back to the CPU. This proof of concept does not amortize CUDA overhead.
func add256CUDA(x, y [4]Word) ([5]Word, error) {
	d, err := openCUDADriver()
	if err != nil {
		return [5]Word{}, fmt.Errorf("open libcuda.so.1: %w", err)
	}

	var a, b [8]uint32
	for i := range x {
		a[2*i], a[2*i+1] = uint32(x[i]), uint32(x[i]>>32)
		b[2*i], b[2*i+1] = uint32(y[i]), uint32(y[i]>>32)
	}

	// A separate goroutine keeps context operations off the caller's locked
	// thread, and lets us retire the worker's thread if CUDA cleanup fails.
	var out [9]uint32
	done := make(chan error)
	go func() { done <- d.addLimbs(&a, &b, &out) }()
	if err := <-done; err != nil {
		return [5]Word{}, err
	}
	if out[8] > 1 {
		return [5]Word{}, fmt.Errorf("add_limbs: invalid carry %d", out[8])
	}
	var sum [5]Word
	for i := range x {
		sum[i] = Word(out[2*i]) | Word(out[2*i+1])<<32
	}
	sum[4] = Word(out[8])
	return sum, nil
}

func cudaCheck(call string, code int32) error {
	if code != 0 {
		return fmt.Errorf("%s: CUresult %d", call, code)
	}
	return nil
}

// addLimbs must run on the disposable worker goroutine started by add256CUDA.
func (d *cudaDriver) addLimbs(x, y *[8]uint32, z *[9]uint32) (err error) {
	if err := cudaCheck("cuInit", d.init(0)); err != nil {
		return err
	}
	var device int32
	if err := cudaCheck("cuDeviceGet(0)", d.deviceGet(&device, 0)); err != nil {
		return err
	}

	runtime.LockOSThread()
	var ctx uintptr
	if err := cudaCheck("cuCtxGetCurrent", d.ctxGetCurrent(&ctx)); err != nil {
		runtime.UnlockOSThread()
		return err
	}
	if ctx != 0 {
		runtime.UnlockOSThread()
		return errors.New("math/big: CUDA worker thread already has a current context")
	}
	if err := cudaCheck("cuCtxCreate_v2", d.ctxCreate(&ctx, 0, device)); err != nil {
		// Do not reuse the thread if the driver left its state uncertain.
		return err
	}
	defer func() {
		// The private context owns its module and all cuMemAlloc allocations,
		// including after partial setup. Destroying it also pops it from the
		// owning thread. On failure the goroutine exits without unlocking,
		// so that no other Go code can inherit the failed context.
		if e := cudaCheck("cuCtxDestroy_v2", d.ctxDestroy(ctx)); e != nil {
			err = errors.Join(err, e)
		} else {
			runtime.UnlockOSThread()
		}
	}()

	var mod, fn uintptr
	image := []byte(add256PTX + "\x00")
	if err := cudaCheck("cuModuleLoadData", d.moduleLoadData(&mod, &image[0])); err != nil {
		return err
	}
	entry := []byte("add_limbs\x00")
	if err := cudaCheck("cuModuleGetFunction(add_limbs)", d.moduleGetFunction(&fn, mod, &entry[0])); err != nil {
		return err
	}

	const inputBytes, outputBytes = 8 * 4, 9 * 4
	var mem [3]uint64 // PTX parameter order: x, y, z (CUdeviceptr).
	for i, size := range [...]uint64{inputBytes, inputBytes, outputBytes} {
		if err := cudaCheck("cuMemAlloc_v2", d.memAlloc(&mem[i], size)); err != nil {
			return err
		}
	}
	if err := cudaCheck("cuMemcpyHtoD_v2(x)", d.memcpyHtoD(mem[0], &x[0], inputBytes)); err != nil {
		return err
	}
	if err := cudaCheck("cuMemcpyHtoD_v2(y)", d.memcpyHtoD(mem[1], &y[0], inputBytes)); err != nil {
		return err
	}

	// cuLaunchKernel copies the argument values during the call. The Go
	// allocation holding those values must be pinned while C can reach it
	// through the parameter array. Keep the allocations separate.
	var pin runtime.Pinner
	pin.Pin(&mem[0])
	defer pin.Unpin()
	params := [...]unsafe.Pointer{unsafe.Pointer(&mem[0]), unsafe.Pointer(&mem[1]), unsafe.Pointer(&mem[2])}
	if err := cudaCheck("cuLaunchKernel", d.launchKernel(fn, 1, 1, 1, 1, 1, 1, 0, 0, &params[0], nil)); err != nil {
		return err
	}
	if err := cudaCheck("cuCtxSynchronize", d.ctxSynchronize()); err != nil {
		return err
	}
	return cudaCheck("cuMemcpyDtoH_v2", d.memcpyDtoH(&z[0], mem[2], outputBytes))
}
