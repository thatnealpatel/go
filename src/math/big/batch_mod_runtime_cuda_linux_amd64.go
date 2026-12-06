// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

// Host-side helpers of the modular device stages: 32-bit limbs, Montgomery
// constants, buffer reuse, launch geometry, and passes of independent
// launches.

import (
	"errors"
	"fmt"
	"sync"
	"sync/atomic"
	"time"
	"unsafe"
)

// cudaPassWords bounds the device words (all buffers) of one pass of a
// modular device stage; larger batches run in several passes, and an
// inversion tree that does not fit stays on the CPU. It keeps every
// kernel index below 2^32 (each buffer has fewer than 2^26 words) and
// matches the memory a session retains between batches (cudaRetainBytes).
// Tests lower it to exercise passes; it must stay at most 2^26.
var cudaPassWords = cudaRetainBytes / 4

var errCUDAResult = errors.New("math/big: CUDA result out of range")

// A cudaStageTime accumulates the kernel, copy and pack times of one
// device stage (see batchDeviceTime). publish adds them to batchDeviceTime
// once the stage has succeeded, so that a CPU fallback reports none.
type cudaStageTime struct{ kernel, copy, pack time.Duration }

func (s *cudaStageTime) publish() {
	batchDeviceTime.kernel.Add(int64(s.kernel))
	batchDeviceTime.copy.Add(int64(s.copy))
	batchDeviceTime.pack.Add(int64(s.pack))
}

// addSince adds the time since t0 to d.
func addSince(d *time.Duration, t0 time.Time) {
	*d += time.Since(t0)
}

// cudaDriverMissing reports whether no CUDA driver library can be loaded,
// so that a device stage can fall back before preparing any data.
func cudaDriverMissing() bool {
	_, err := openCUDADriver()
	return err != nil
}

// limbs32Len returns the number of 32-bit limbs of x.
func limbs32Len(x nat) int {
	return (x.bitLen() + 31) / 32
}

// putLimbs32 writes x as little-endian 32-bit limbs to dst, zero-padded.
// x must fit in len(dst) limbs.
func putLimbs32(dst []uint32, x nat) {
	clear(dst)
	for i, w := range x { // _W == 64 on amd64
		dst[2*i] = uint32(w)
		if hi := uint32(w >> 32); hi != 0 {
			dst[2*i+1] = hi
		}
	}
}

// putLimbs32Lane writes x as little-endian 32-bit limbs to the words of
// job j from word row on in a buffer interleaved by job (word w of job j
// at dst[w*stride+j]). The cells must be zero, and x must fit.
func putLimbs32Lane(dst []uint32, stride, j, row int, x nat) {
	for i, w := range x { // _W == 64 on amd64
		dst[(row+2*i)*stride+j] = uint32(w)
		if hi := uint32(w >> 32); hi != 0 {
			dst[(row+2*i+1)*stride+j] = hi
		}
	}
}

// natFromLimbs32 sets z (of length (len(src)+1)/2) to the little-endian
// 32-bit limbs src and returns it normalized.
func natFromLimbs32(z nat, src []uint32) nat {
	clear(z)
	for i, v := range src {
		z[i/2] |= Word(v) << (32 * (i % 2))
	}
	return z.norm()
}

// A cudaMont holds the Montgomery constants of an odd modulus m > 1 for
// R = 2^(32n), where n is the number of 32-bit limbs of m.
type cudaMont struct {
	m  nat
	n  int
	mp uint32 // -m^-1 mod 2^32
	rr nat    // R^2 mod m
	rm nat    // R mod m, if requested
}

func newCudaMont(stk *stack, m nat, withRm bool) *cudaMont {
	n := limbs32Len(m)
	// -m^-1 mod 2^64 as in expNNMontgomery; its low half is -m^-1 mod 2^32.
	k0 := 2 - m[0]
	t := m[0] - 1
	for i := 1; i < _W; i <<= 1 {
		t *= t
		k0 *= t + 1
	}
	c := &cudaMont{m: m, n: n, mp: uint32(-k0)}
	_, c.rr = nat(nil).div(stk, nil, nat(nil).lsh(natOne, uint(64*n)), m)
	if withRm {
		_, c.rm = nat(nil).div(stk, nil, nat(nil).lsh(natOne, uint(32*n)), m)
	}
	return c
}

// A cudaMontCache computes the constants of each distinct modulus value of
// a batch once.
type cudaMontCache struct {
	stk    *stack
	withRm bool
	mods   map[string]*cudaMont
}

func (c *cudaMontCache) get(m nat) *cudaMont {
	// The moduli are inputs, not modified during the batch.
	key := unsafe.Slice((*byte)(unsafe.Pointer(&m[0])), len(m)*_S)
	if mc := c.mods[string(key)]; mc != nil {
		return mc
	}
	if c.mods == nil {
		c.mods = make(map[string]*cudaMont)
	}
	mc := newCudaMont(c.stk, m, c.withRm)
	c.mods[string(key)] = mc
	return mc
}

// A cudaArena hands out device buffers and takes them back at the end of a
// pass, so that later passes reuse buffers of the same sizes instead of
// allocating more device memory within one batch.
type cudaArena struct {
	w    *cudaWorker
	free map[int][]cudaMem
	used []cudaMem
}

func (a *cudaArena) alloc(words int) (cudaMem, error) {
	var m cudaMem
	if l := a.free[words]; len(l) > 0 {
		m, a.free[words] = l[len(l)-1], l[:len(l)-1]
	} else {
		var err error
		if m, err = a.w.alloc(words); err != nil {
			return cudaMem{}, err
		}
	}
	a.used = append(a.used, m)
	return m, nil
}

func (a *cudaArena) release() {
	if a.free == nil {
		a.free = make(map[int][]cudaMem)
	}
	for _, m := range a.used {
		a.free[m.words] = append(a.free[m.words], m)
	}
	a.used = a.used[:0]
}

// modView returns words words of m starting at word off.
func modView(m cudaMem, off, words int) cudaMem {
	if off < 0 || words <= 0 || off+words > m.words {
		panic("math/big: CUDA buffer view out of range")
	}
	return cudaMem{m.ptr + 4*uint64(off), words}
}

// cudaModBlock is the number of threads per block of the modular routes'
// launches, a multiple of 32. One warp per block is the best measured so
// far: on an RTX 3060 Ti, 256 full 2048-bit exponentiations took 2.2s
// with 32 threads per block, 2.6s with 64, 4.5s with 128 and 8.2s with
// 256 (1024 jobs: 3.1s, 2.8s, 4.6s, 8.3s). Those batches are at most 32
// warps, fewer blocks than the device has multiprocessors, so they show
// only that spreading a small batch helps; nothing is measured for a
// batch that fills the device. The cuda test binary can change the
// value to compare geometries.
var cudaModBlock = 32

// cudaGrid returns a one-dimensional launch geometry with at least jobs
// threads (tx < jobs do the work; ty = 0).
func cudaGrid(jobs int) (grid, block [3]uint32) {
	bx := cudaModBlock
	if jobs < bx {
		bx = (jobs + 31) &^ 31
	}
	gx := (jobs + bx - 1) / bx
	return [3]uint32{uint32(gx), 1, 1}, [3]uint32{uint32(bx), 1, 1}
}

// checkU32 reports an error unless 0 < v < 2^32 for every v: the kernels
// compute buffer indices and loop bounds in uint32.
func checkU32(what string, v ...int) error {
	for _, v := range v {
		if v <= 0 || v >= 1<<32 {
			return fmt.Errorf("math/big: CUDA %s bound %d outside (0, 2^32)", what, v)
		}
	}
	return nil
}

// A cudaJobLaunch is one launch of independent one-thread jobs: buffers in
// the kernel's parameter order, then its u32 scalars.
type cudaJobLaunch struct {
	jobs    int
	words   []int    // the size of each buffer
	scalars []uint32 // after the buffers
	out     int      // the buffer to download
	// pack returns the host contents of the input buffers (nil for
	// outputs and scratch); unpack consumes the downloaded output.
	pack   func() ([][]uint32, error)
	unpack func(out []uint32) error
}

// cudaKernelLaunches counts the launches that cudaRunPasses completed, by
// PTX entry name (string -> *atomic.Uint64), so that tests can tell which
// kernel a route ran.
var cudaKernelLaunches sync.Map

func cudaKernelLaunchCount(entry string) *atomic.Uint64 {
	c, _ := cudaKernelLaunches.LoadOrStore(entry, new(atomic.Uint64))
	return c.(*atomic.Uint64)
}

func (l *cudaJobLaunch) total() int {
	t := 0
	for _, w := range l.words {
		t += w
	}
	return t
}

// cudaRunPasses runs the launches of entry in image in passes of at most
// cudaPassWords device words (a larger launch runs alone): each pass
// packs and uploads its inputs, launches everything, synchronizes once,
// and downloads and unpacks every output. Kernel, copy and pack times go
// to dt.
func cudaRunPasses(w *cudaWorker, dt *cudaStageTime, image, entry string, ls []*cudaJobLaunch) error {
	fn, err := w.function(image, entry)
	if err != nil {
		return err
	}
	for _, l := range ls {
		if err := checkU32(entry+" buffer", l.words...); err != nil {
			return err
		}
		if l.jobs <= 0 || l.jobs > cudaPassWords {
			return fmt.Errorf("math/big: %s launch of %d jobs", entry, l.jobs)
		}
	}
	ar := cudaArena{w: w}
	for len(ls) > 0 {
		k, words := 1, ls[0].total()
		for k < len(ls) && words+ls[k].total() <= cudaPassWords {
			words += ls[k].total()
			k++
		}
		pass := ls[:k]
		ls = ls[k:]

		t := time.Now()
		in := make([][][]uint32, k)
		for j, l := range pass {
			if in[j], err = l.pack(); err != nil {
				return err
			}
		}
		addSince(&dt.pack, t)

		t = time.Now()
		mem := make([][]cudaMem, k)
		for j, l := range pass {
			mem[j] = make([]cudaMem, len(l.words))
			for b, words := range l.words {
				if mem[j][b], err = ar.alloc(words); err != nil {
					return err
				}
				if b < len(in[j]) && in[j][b] != nil {
					if err := w.copyIn(mem[j][b], in[j][b]); err != nil {
						return err
					}
				}
			}
		}
		addSince(&dt.copy, t)

		t = time.Now()
		for j, l := range pass {
			args := make([]cudaArg, 0, len(l.words)+len(l.scalars))
			for _, m := range mem[j] {
				args = append(args, cudaPtr(m))
			}
			for _, v := range l.scalars {
				args = append(args, cudaU32(v))
			}
			grid, block := cudaGrid(l.jobs)
			if err := w.launch(fn, grid, block, args...); err != nil {
				return err
			}
		}
		if err := w.sync(); err != nil {
			return err
		}
		addSince(&dt.kernel, t)
		cudaKernelLaunchCount(entry).Add(uint64(k))

		t = time.Now()
		out := make([][]uint32, k)
		for j, l := range pass {
			out[j] = make([]uint32, l.words[l.out])
			if err := w.copyOut(out[j], mem[j][l.out]); err != nil {
				return err
			}
		}
		addSince(&dt.copy, t)

		t = time.Now()
		for j, l := range pass {
			if err := l.unpack(out[j]); err != nil {
				return err
			}
		}
		addSince(&dt.pack, t)
		ar.release()
	}
	return nil
}
