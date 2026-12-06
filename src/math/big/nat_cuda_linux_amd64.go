// CUDA driver bindings adapted from hellojensen; see LICENSE.hellojensen.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

import (
	_ "embed"
	"fmt"
)

//go:embed add256.ptx
var add256PTX string

// cudaAddRoute counts device sums published by nat.add.
var cudaAddRoute = &cudaRoute{name: "nat.add"}

// cudaAddEnabled enables the four-word route of nat.add, the integration
// control of the cuda build. The cuda test binary can turn it off, so
// that the CPU stages of other benchmarks do not pay for it.
var cudaAddEnabled = true

// add attempts the addition of two four-word operands on CUDA and uses
// the CPU for other sizes and on any device error. Do not touch z until
// the device operation (including context cleanup) has succeeded: z may alias
// either input, which the CPU still needs if the device fails.
func (z nat) add(x, y nat) nat {
	if len(x) != 4 || len(y) != 4 || !cudaAddEnabled {
		return z.addCPU(x, y)
	}
	sum, err := add256CUDA([4]Word(x), [4]Word(y))
	if err != nil {
		return z.addCPU(x, y)
	}
	z = z.make(len(sum))
	copy(z, sum[:])
	cudaAddRoute.publish()
	return z.norm()
}

// add256CUDA performs the addition on device 0 or reports an error. It never
// falls back to the CPU. This proof of concept does not amortize CUDA
// overhead: by default (cold) every call creates and destroys a context.
func add256CUDA(x, y [4]Word) ([5]Word, error) {
	var a, b [8]uint32
	for i := range x {
		a[2*i], a[2*i+1] = uint32(x[i]), uint32(x[i]>>32)
		b[2*i], b[2*i+1] = uint32(y[i]), uint32(y[i]>>32)
	}

	var out [9]uint32
	err := cudaRun(func(w *cudaWorker) error {
		fn, err := w.function(add256PTX, "add_limbs")
		if err != nil {
			return err
		}
		var mem [3]cudaMem // PTX parameter order: x, y, z.
		for i, words := range [...]int{len(a), len(b), len(out)} {
			if mem[i], err = w.alloc(words); err != nil {
				return err
			}
		}
		if err := w.copyIn(mem[0], a[:]); err != nil {
			return err
		}
		if err := w.copyIn(mem[1], b[:]); err != nil {
			return err
		}
		one := [3]uint32{1, 1, 1}
		if err := w.launch(fn, one, one, cudaPtr(mem[0]), cudaPtr(mem[1]), cudaPtr(mem[2])); err != nil {
			return err
		}
		if err := w.sync(); err != nil {
			return err
		}
		return w.copyOut(out[:], mem[2])
	})
	if err != nil {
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
