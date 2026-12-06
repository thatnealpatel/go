// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

// Device multiplication routes: the scalar nat.mul/nat.sqr route
// (experiment 1), the mulBatch host-to-host batch and the mulPairsBatch
// resident pipeline (experiment 2). All use the proved kernels MulCols
// (mulcols.ptx: one thread per column of each job) and Carry (carry.ptx:
// one sequential thread per job); their contracts are in
// _gen/kernels/mulcols_test.go.
//
// Operands go to the device as little-endian u32 limbs: on amd64 a Word is
// two such limbs, so a nat is reinterpreted (natLimbs), never repacked.

import (
	_ "embed"
	"fmt"
	"sync/atomic"
	"time"
	"unsafe"
)

//go:embed mulcols.ptx
var mulColsPTX string

//go:embed carry.ptx
var carryPTX string

// Each route counts the device results it published to its caller.
var (
	cudaMulRoute      = &cudaRoute{name: "nat.mul"}
	cudaSqrRoute      = &cudaRoute{name: "nat.sqr"}
	cudaMulBatchRoute = &cudaRoute{name: "mulBatch"}
	cudaMulPairsRoute = &cudaRoute{name: "mulPairsBatch"}
)

// cudaMulEnabled enables the scalar route of nat.mul and nat.sqr. No
// crossover has been measured, so it is off by default.
var cudaMulEnabled = false

// Bounds of the scalar route, in Words. cudaMulMinWords is a placeholder,
// not a measured crossover. cudaMulMaxWords bounds the product: the
// kernel is quadratic (2^34 limb products for two 2^16-Word operands, the
// largest BenchmarkIntMul case), and the device workspace is about 16
// bytes per u32 limb of the product.
var (
	cudaMulMinWords = 1 << 10
	cudaMulMaxWords = 1 << 18
)

// cudaMulHostCarry selects how the scalar route resolves the column sums
// of MulCols into limbs: on the host (true, the default), downloading
// three words per column, or with the Carry kernel, downloading one word
// per limb. Carry runs one sequential GPU thread per job, so for one huge
// job it is a serial loop of dependent global loads on a single slow
// thread (and may hit display watchdogs), while the host pass is a
// streaming loop over memory and costs 2 more words of transfer per
// column. The batch routes always use the Carry kernel: there it runs one
// thread per job, and the pipeline keeps its results on the device.
var cudaMulHostCarry = true

// Batch limits. cudaMulBatchChunk bounds the jobs of one launch (the grid
// y limit is 65535; tests lower it to exercise chunking), and
// cudaMulBatchMaxWords bounds the device workspace of one batch in u32
// words; a larger batch is computed on the CPU.
var (
	cudaMulBatchChunk    = 65535
	cudaMulBatchMaxWords = 1 << 28
)

// cudaMulXfer counts the bytes the multiplication routes copied to and
// from the device, so that tests can check what a route downloads.
var cudaMulXfer struct{ in, out atomic.Uint64 }

// natLimbs returns the little-endian u32 limbs of x, sharing its storage.
func natLimbs(x nat) []uint32 {
	if len(x) == 0 {
		return nil
	}
	return unsafe.Slice((*uint32)(unsafe.Pointer(&x[0])), 2*len(x))
}

// A Word must be two u32 limbs for natLimbs.
var _ = [1]struct{}{}[_W-64]

// cudaView returns words [off, off+n) of the device buffer m.
func cudaView(m cudaMem, off, n int) (cudaMem, error) {
	if off < 0 || n <= 0 || off > m.words-n {
		return cudaMem{}, fmt.Errorf("math/big: CUDA view [%d, %d+%d) outside a %d-word buffer", off, off, n, m.words)
	}
	return cudaMem{m.ptr + 4*uint64(off), n}, nil
}

// mulChunk returns the most jobs of nx-by-ny limbs that one launch of
// MulCols and of Carry may take, or 0 if not even one fits.
//
// Both kernels compute every index as a u32, relative to the buffers of
// the launch, so no value they form may reach 2^32. With nc = nx+ny-1
// columns and J jobs, the largest are (tx < nc, ty < J, i < nx):
//
//	MulCols  nx+ny = nc+1; ty*nx+i <= J*nx-1; ty*ny+tx <= (J-1)*ny+nc-1;
//	         3*(ty*nc+tx)+2 <= 3*J*nc-1
//	Carry    3*tx*nc+3*nc = 3*J*nc (ci after the last column of job J-1);
//	         tx*(nx+ny)+nc <= J*(nx+ny)-1
//
// and each is at most 3*J*nc, so J <= (2^32-1)/(3*nc) suffices. The grid
// y limit (65535) bounds J for MulCols, whose job is %ctaid.y.
func mulChunk(nx, ny int) int {
	if nx < 1 || ny < 1 || nx+ny > 1<<32-1 {
		return 0
	}
	nc := nx + ny - 1
	return min((1<<32-1)/(3*nc), 65535, cudaMulBatchChunk)
}

// cudaMulBlock is the number of threads per block of the multiplication
// routes' launches, a multiple of 32. It is a placeholder, not a tuned
// value: the cuda test binary can change it to compare geometries.
var cudaMulBlock = 256

// cudaLinearGrid returns a grid of 1-D blocks with at least n threads.
func cudaLinearGrid(n int) (grid, block [3]uint32) {
	bx := min(cudaMulBlock, (n+31)&^31)
	return [3]uint32{uint32((n + bx - 1) / bx), 1, 1}, [3]uint32{uint32(bx), 1, 1}
}

// A mulDev is a multiplication route's view of a cudaWorker. It checks
// each launch against the kernel contracts and accounts device time
// (batchDeviceTime) and transfers (cudaMulXfer).
type mulDev struct {
	w                  *cudaWorker
	fnMulCols, fnCarry uintptr
	kernel, transfer   time.Duration
	bytesIn, bytesOut  uint64
}

func newMulDev(w *cudaWorker) (*mulDev, error) {
	d := &mulDev{w: w}
	var err error
	if d.fnMulCols, err = w.function(mulColsPTX, "mulcols"); err != nil {
		return nil, err
	}
	if d.fnCarry, err = w.function(carryPTX, "carry"); err != nil {
		return nil, err
	}
	return d, nil
}

// done adds the call's device time and transfers to the totals.
func (d *mulDev) done() {
	batchDeviceTime.kernel.Add(int64(d.kernel))
	batchDeviceTime.copy.Add(int64(d.transfer))
	cudaMulXfer.in.Add(d.bytesIn)
	cudaMulXfer.out.Add(d.bytesOut)
}

func (d *mulDev) copyIn(dst cudaMem, src []uint32) error {
	t := time.Now()
	err := d.w.copyIn(dst, src)
	d.transfer += time.Since(t)
	d.bytesIn += 4 * uint64(len(src))
	return err
}

func (d *mulDev) copyOut(dst []uint32, src cudaMem) error {
	t := time.Now()
	err := d.w.copyOut(dst, src)
	d.transfer += time.Since(t)
	d.bytesOut += 4 * uint64(len(dst))
	return err
}

// kernels runs launch, which starts kernels, and waits for them; the time
// from the first launch through synchronize is kernel time.
func (d *mulDev) kernels(launch func() error) error {
	t := time.Now()
	err := launch()
	if err == nil {
		err = d.w.sync()
	}
	d.kernel += time.Since(t)
	return err
}

// mulCols launches MulCols for jobs products x_j·y_j of nx-by-ny limbs:
// column sums in c (3*jobs*nc words), operands in x (jobs*nx) and y
// (jobs*ny). x and y may be the same buffer.
func (d *mulDev) mulCols(c, x, y cudaMem, nx, ny, jobs int) error {
	nc := nx + ny - 1
	if jobs < 1 || jobs > mulChunk(nx, ny) || c.words != 3*jobs*nc || x.words != jobs*nx || y.words != jobs*ny {
		return fmt.Errorf("math/big: MulCols launch of %d %dx%d jobs outside its contract", jobs, nx, ny)
	}
	grid, block := cudaLinearGrid(nc) // tx = column
	grid[1] = uint32(jobs)            // ty = job
	return d.w.launch(d.fnMulCols, grid, block, cudaPtr(c), cudaPtr(x), cudaPtr(y),
		cudaU32(uint32(nx)), cudaU32(uint32(ny)), cudaU32(uint32(jobs)))
}

// carryCols launches Carry for jobs products of nx-by-ny limbs: limbs in z
// (jobs*(nx+ny) words) from the column sums in c.
func (d *mulDev) carryCols(z, c cudaMem, nx, ny, jobs int) error {
	nc := nx + ny - 1
	if jobs < 1 || jobs > mulChunk(nx, ny) || c.words != 3*jobs*nc || z.words != jobs*(nx+ny) {
		return fmt.Errorf("math/big: Carry launch of %d %dx%d jobs outside its contract", jobs, nx, ny)
	}
	grid, block := cudaLinearGrid(jobs) // tx = job, ty = 0
	return d.w.launch(d.fnCarry, grid, block, cudaPtr(z), cudaPtr(c),
		cudaU32(uint32(nx)), cudaU32(uint32(ny)), cudaU32(uint32(jobs)))
}

// mulCarryHost is the host carry pass of the scalar route: for one job it
// resolves the nc = len(c)/3 column sums in c into nc+1 limbs in z. It
// mirrors, operation for operation, the arithmetic of the Carry kernel
// (_gen/kernels/carry.go). It is tested against that kernel's Go oracle
// (TestCUDAMulCarryOracle) but is not covered by the kernel's proof. It
// reports false if the final carry does not fit a limb, which no MulCols
// result allows.
func mulCarryHost(z, c []uint32) bool {
	nc := len(c) / 3
	z = z[:nc+1]
	var cr uint64
	for i := range nc {
		s0 := uint64(c[3*i]) + cr&0xffffffff
		z[i] = uint32(s0)
		s1 := uint64(c[3*i+1]) + cr>>32 + s0>>32
		cr = s1 + uint64(c[3*i+2])<<32
	}
	z[nc] = uint32(cr)
	return cr>>32 == 0
}

// longerFirst returns p and q, the longer first.
func longerFirst(p, q nat) (nat, nat) {
	if len(p) < len(q) {
		return q, p
	}
	return p, q
}

// trimLimbs returns l without its zero top limbs.
func trimLimbs(l []uint32) []uint32 {
	n := len(l)
	for n > 0 && l[n-1] == 0 {
		n--
	}
	return l[:n]
}

// mul sets z = x*y, using stk for temporary storage.
// The caller may pass stk == nil to request that mul obtain and release one itself.
func (z nat) mul(stk *stack, x, y nat) nat {
	if mulDeviceEligible(len(x), len(y)) {
		if p, ok := z.mulDevice(x, y); ok {
			cudaMulRoute.publish()
			return p
		}
	}
	return z.mulCPU(stk, x, y)
}

// sqr sets z = x*x, using stk for temporary storage.
// The caller may pass stk == nil to request that sqr obtain and release one itself.
func (z nat) sqr(stk *stack, x nat) nat {
	if mulDeviceEligible(len(x), len(x)) {
		if p, ok := z.mulDevice(x, x); ok {
			cudaSqrRoute.publish()
			return p
		}
	}
	return z.sqrCPU(stk, x)
}

// mulDeviceEligible reports whether the scalar route takes an m-by-n-word product.
func mulDeviceEligible(m, n int) bool {
	return cudaMulEnabled && min(m, n) > 0 && max(m, n) >= cudaMulMinWords && m+n <= cudaMulMaxWords
}

// mulDevice computes x*y (every limb, normalized) on the device: one job
// of MulCols with one thread per column, then the carry pass that
// cudaMulHostCarry selects. If x and y are the same nat (a square), the
// device reads both from one buffer. z may alias x or y: z is written
// only after the device work has succeeded. Operands that are zero, or
// whose product the kernels' u32 indices cannot address, are left to the
// CPU.
func (z nat) mulDevice(x, y nat) (nat, bool) {
	square := len(x) == len(y) && &x[0] == &y[0]
	xl, yl := trimLimbs(natLimbs(x)), trimLimbs(natLimbs(y))
	nx, ny := len(xl), len(yl)
	if nx == 0 || ny == 0 || mulChunk(nx, ny) < 1 {
		return z, false
	}
	nz := nx + ny
	nc := nz - 1
	hostCarry := cudaMulHostCarry
	var cols []uint32 // host carry: the column sums
	var stage nat     // device carry: the product
	if hostCarry {
		cols = make([]uint32, 3*nc)
	} else {
		stage = make(nat, (nz+1)/2)
	}
	err := cudaRun(func(w *cudaWorker) error {
		d, err := newMulDev(w)
		if err != nil {
			return err
		}
		defer d.done()
		words := nz
		if square {
			words = nx
		}
		in, err := w.alloc(words)
		if err != nil {
			return err
		}
		xin, _ := cudaView(in, 0, nx)
		yin := xin
		if err := d.copyIn(xin, xl); err != nil {
			return err
		}
		if !square {
			yin, _ = cudaView(in, nx, ny)
			if err := d.copyIn(yin, yl); err != nil {
				return err
			}
		}
		c, err := w.alloc(3 * nc)
		if err != nil {
			return err
		}
		if hostCarry {
			if err := d.kernels(func() error { return d.mulCols(c, xin, yin, nx, ny, 1) }); err != nil {
				return err
			}
			return d.copyOut(cols, c)
		}
		out, err := w.alloc(nz)
		if err != nil {
			return err
		}
		err = d.kernels(func() error {
			if err := d.mulCols(c, xin, yin, nx, ny, 1); err != nil {
				return err
			}
			return d.carryCols(out, c, nx, ny, 1)
		})
		if err != nil {
			return err
		}
		return d.copyOut(natLimbs(stage)[:nz], out)
	})
	if err != nil {
		return z, false
	}
	if alias(z, x) || alias(z, y) {
		z = nil // x and y must stay intact until z is complete
	}
	if !hostCarry {
		return z.set(stage).norm(), true
	}
	t := time.Now()
	r := z.make((nz + 1) / 2)
	zl := natLimbs(r)
	clear(zl[nz:])
	ok := mulCarryHost(zl, cols)
	batchDeviceTime.pack.Add(int64(time.Since(t)))
	if !ok {
		return z, false // r does not alias x or y: the CPU can still compute
	}
	return r.norm(), true
}

func mulBatch(z, x, y []*Int) {
	checkBatch(len(z), x, y)
	var t []Int
	var n int
	ok := false
	if cudaBatchEnabled {
		t, n, ok = mulBatchDevice(x, y)
	}
	if !ok {
		t, n = mulBatchStage(x, y), 0
	}
	commitBatch(z, t, nil)
	cudaMulBatchRoute.published.Add(uint64(n))
}

func mulPairsBatch(z, a, b, c, d []*Int) {
	checkBatch(len(z), a, b, c, d)
	var t []Int
	var n int
	ok := false
	if cudaBatchEnabled {
		t, n, ok = mulPairsBatchDevice(a, b, c, d)
	}
	if !ok {
		ab := mulBatchStage(a, b)
		cd := mulBatchStage(c, d)
		t, n = mulBatchStage(intPtrs(ab), intPtrs(cd)), 0
	}
	commitBatch(z, t, nil)
	cudaMulPairsRoute.published.Add(uint64(n))
}

// A mulGroup is the jobs of a batch that share one shape: operands of
// w[k] Words each (w[0] >= w[1], and for pairs also w[2] >= w[3]). Jobs
// are grouped by exact shape rather than padded to a common one: the
// work of a padded job grows with the square of the padding, while a
// group costs only its launches (one upload and one download serve the
// whole batch). The benchmark batches have one shape.
type mulGroup struct {
	w     [4]int
	items []int // batch indices, in order
	in    int   // offset of the group's operands in the batch's operand Words
	out   int   // offset of its products in the batch's product Words
	mid   int   // pairs: offset of its inner products in the intermediate Words
	chunk int   // most jobs per launch
}

// mulGroups groups the items i of a batch of n by shape key(i), leaving
// out those that key reports false for (computed on the host), and sets
// each group's chunk from the operand shapes, in limbs, of the launches
// that limbs lists for it. It reports false if there is no device job or
// a launch cannot take even one job.
func mulGroups(n int, key func(i int) ([4]int, bool), limbs func(w [4]int) [][2]int) (gs []mulGroup, jobs int, ok bool) {
	index := make(map[[4]int]int)
	for i := range n {
		k, dev := key(i)
		if !dev {
			continue
		}
		g, seen := index[k]
		if !seen {
			g = len(gs)
			index[k] = g
			gs = append(gs, mulGroup{w: k})
		}
		gs[g].items = append(gs[g].items, i)
		jobs++
	}
	if jobs == 0 {
		return nil, 0, false
	}
	for i := range gs {
		g := &gs[i]
		g.chunk = 65535
		for _, s := range limbs(g.w) {
			g.chunk = min(g.chunk, mulChunk(s[0], s[1]))
		}
		if g.chunk < 1 {
			return nil, 0, false
		}
	}
	return gs, jobs, true
}

// mulBatchDevice returns t[i] = x[i]*y[i] (each item as Int.Mul computes
// it) and the number of items computed on the device, or reports false.
// Items with a zero operand are zero, computed on the host; the others
// are grouped by shape (mulGroup), and each group runs MulCols with one
// job per grid row and then Carry, in chunks of at most mulChunk jobs.
// The batch makes one upload of all operands and one download of all
// products: it measures host-to-host batch latency.
func mulBatchDevice(x, y []*Int) ([]Int, int, bool) {
	checkBatch(len(x), y)
	gs, jobs, ok := mulGroups(len(x), func(i int) ([4]int, bool) {
		a, b := len(x[i].abs), len(y[i].abs)
		return [4]int{max(a, b), min(a, b)}, a > 0 && b > 0
	}, func(w [4]int) [][2]int { return [][2]int{{2 * w[0], 2 * w[1]}} })
	if !ok {
		return nil, 0, false
	}
	// The operands and the products both take w[0]+w[1] Words per job.
	var words, cols int
	for i := range gs {
		g := &gs[i]
		g.in, g.out = words, words
		words += len(g.items) * (g.w[0] + g.w[1])
		cols = max(cols, 3*min(len(g.items), g.chunk)*(2*(g.w[0]+g.w[1])-1))
	}
	if 4*words+cols > cudaMulBatchMaxWords {
		return nil, 0, false
	}
	var out nat
	var pack time.Duration
	err := cudaRun(func(w *cudaWorker) error {
		// Pack the operands once a session is open: without a device,
		// the fallback does no packing.
		start := time.Now()
		in := make(nat, words)
		out = make(nat, words)
		for _, g := range gs {
			xo, yo := g.in, g.in+len(g.items)*g.w[0]
			for j, i := range g.items {
				a, b := longerFirst(x[i].abs, y[i].abs)
				copy(in[xo+j*g.w[0]:], a)
				copy(in[yo+j*g.w[1]:], b)
			}
		}
		pack = time.Since(start)
		d, err := newMulDev(w)
		if err != nil {
			return err
		}
		defer d.done()
		din, err := w.alloc(2 * words)
		if err != nil {
			return err
		}
		dc, err := w.alloc(cols)
		if err != nil {
			return err
		}
		dout, err := w.alloc(2 * words)
		if err != nil {
			return err
		}
		if err := d.copyIn(din, natLimbs(in)); err != nil {
			return err
		}
		err = d.kernels(func() error {
			for _, g := range gs {
				nx, ny := 2*g.w[0], 2*g.w[1]
				xo, yo := 2*g.in, 2*g.in+len(g.items)*nx
				for j0 := 0; j0 < len(g.items); j0 += g.chunk {
					J := min(g.chunk, len(g.items)-j0)
					if err := d.product(dout, dc, din, din, 2*g.out+j0*(nx+ny), xo+j0*nx, yo+j0*ny, nx, ny, J); err != nil {
						return err
					}
				}
			}
			return nil
		})
		if err != nil {
			return err
		}
		return d.copyOut(natLimbs(out), dout)
	})
	if err != nil {
		return nil, 0, false
	}
	start := time.Now()
	t := make([]Int, len(x))
	for _, g := range gs {
		w := g.w[0] + g.w[1]
		for j, i := range g.items {
			o := g.out + j*w
			t[i].abs = out[o : o+w : o+w].norm()
			t[i].neg = x[i].neg != y[i].neg // both operands are nonzero
		}
	}
	batchDeviceTime.pack.Add(int64(pack + time.Since(start)))
	return t, jobs, true
}

// product launches MulCols and Carry for J jobs of nx-by-ny limbs, with
// operands at limb offsets xo of x and yo of y and products at limb offset
// zo of z, using the start of c for the column sums. Launches on the
// session's stream run in order, so later products may reuse c.
func (d *mulDev) product(z, c, x, y cudaMem, zo, xo, yo, nx, ny, J int) error {
	nc := nx + ny - 1
	cv, err := cudaView(c, 0, 3*J*nc)
	if err != nil {
		return err
	}
	xv, err := cudaView(x, xo, J*nx)
	if err != nil {
		return err
	}
	yv, err := cudaView(y, yo, J*ny)
	if err != nil {
		return err
	}
	zv, err := cudaView(z, zo, J*(nx+ny))
	if err != nil {
		return err
	}
	if err := d.mulCols(cv, xv, yv, nx, ny, J); err != nil {
		return err
	}
	return d.carryCols(zv, cv, nx, ny, J)
}

// mulPairsBatchDevice returns t[i] = (a[i]*b[i]) * (c[i]*d[i]) and the
// number of items computed on the device, or reports false. It is the
// resident pipeline: the inner products a·b and c·d are computed and
// carried on the device into the layouts that the outer MulCols reads as
// its x and y buffers (Carry writes job j's nx+ny limbs at j*(nx+ny),
// which is MulCols's x layout for nx' = nx+ny), and only the outer
// products are downloaded. Items with a zero operand are zero, computed
// on the host; the others are grouped by their four operand lengths.
func mulPairsBatchDevice(a, b, c, d []*Int) ([]Int, int, bool) {
	checkBatch(len(a), b, c, d)
	gs, jobs, ok := mulGroups(len(a), func(i int) ([4]int, bool) {
		wa, wb, wc, wd := len(a[i].abs), len(b[i].abs), len(c[i].abs), len(d[i].abs)
		return [4]int{max(wa, wb), min(wa, wb), max(wc, wd), min(wc, wd)}, min(wa, wb, wc, wd) > 0
	}, func(w [4]int) [][2]int {
		return [][2]int{{2 * w[0], 2 * w[1]}, {2 * w[2], 2 * w[3]}, {2 * (w[0] + w[1]), 2 * (w[2] + w[3])}}
	})
	if !ok {
		return nil, 0, false
	}
	// Operands, inner products and outer products all take
	// w[0]+w[1]+w[2]+w[3] Words per job.
	var words, cols int
	for i := range gs {
		g := &gs[i]
		g.in, g.mid, g.out = words, words, words
		w := g.w[0] + g.w[1] + g.w[2] + g.w[3]
		words += len(g.items) * w
		cols = max(cols, 3*min(len(g.items), g.chunk)*(2*w-1))
	}
	if 6*words+cols > cudaMulBatchMaxWords {
		return nil, 0, false
	}
	var out nat
	var pack time.Duration
	err := cudaRun(func(w *cudaWorker) error {
		// Pack the operands once a session is open: without a device,
		// the fallback does no packing.
		start := time.Now()
		in := make(nat, words)
		out = make(nat, words)
		for _, g := range gs {
			// Regions of len(g.items) operands each: the longer and the
			// shorter of a[i] and b[i], then of c[i] and d[i].
			n := len(g.items)
			o := [4]int{g.in}
			for k := 1; k < 4; k++ {
				o[k] = o[k-1] + n*g.w[k-1]
			}
			for j, i := range g.items {
				p, q := longerFirst(a[i].abs, b[i].abs)
				r, s := longerFirst(c[i].abs, d[i].abs)
				copy(in[o[0]+j*g.w[0]:], p)
				copy(in[o[1]+j*g.w[1]:], q)
				copy(in[o[2]+j*g.w[2]:], r)
				copy(in[o[3]+j*g.w[3]:], s)
			}
		}
		pack = time.Since(start)
		dev, err := newMulDev(w)
		if err != nil {
			return err
		}
		defer dev.done()
		var buf [4]cudaMem // operands, inner products, outer products, columns
		for k, n := range [...]int{2 * words, 2 * words, 2 * words, cols} {
			if buf[k], err = w.alloc(n); err != nil {
				return err
			}
		}
		din, dmid, dout, dc := buf[0], buf[1], buf[2], buf[3]
		if err := dev.copyIn(din, natLimbs(in)); err != nil {
			return err
		}
		err = dev.kernels(func() error {
			for _, g := range gs {
				n := len(g.items)
				// Limbs per operand, and limb offsets of the regions.
				la, lb, lc, ld := 2*g.w[0], 2*g.w[1], 2*g.w[2], 2*g.w[3]
				ao := 2 * g.in
				bo := ao + n*la
				co := bo + n*lb
				do := co + n*lc
				abo := 2 * g.mid
				cdo := abo + n*(la+lb)
				for j0 := 0; j0 < n; j0 += g.chunk {
					J := min(g.chunk, n-j0)
					if err := dev.product(dmid, dc, din, din, abo+j0*(la+lb), ao+j0*la, bo+j0*lb, la, lb, J); err != nil {
						return err
					}
					if err := dev.product(dmid, dc, din, din, cdo+j0*(lc+ld), co+j0*lc, do+j0*ld, lc, ld, J); err != nil {
						return err
					}
					if err := dev.product(dout, dc, dmid, dmid, 2*g.out+j0*(la+lb+lc+ld), abo+j0*(la+lb), cdo+j0*(lc+ld), la+lb, lc+ld, J); err != nil {
						return err
					}
				}
			}
			return nil
		})
		if err != nil {
			return err
		}
		return dev.copyOut(natLimbs(out), dout)
	})
	if err != nil {
		return nil, 0, false
	}
	start := time.Now()
	t := make([]Int, len(a))
	for _, g := range gs {
		w := g.w[0] + g.w[1] + g.w[2] + g.w[3]
		for j, i := range g.items {
			o := g.out + j*w
			t[i].abs = out[o : o+w : o+w].norm()
			t[i].neg = a[i].neg != b[i].neg != (c[i].neg != d[i].neg) // all operands are nonzero
		}
	}
	batchDeviceTime.pack.Add(int64(pack + time.Since(start)))
	return t, jobs, true
}
