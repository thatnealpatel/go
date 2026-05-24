// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package big

var (
	// Operands that are shorter than basicSqrThreshold are squared using
	// "grade school" multiplication; for operands longer than karatsubaSqrThreshold
	// we use the Karatsuba algorithm optimized for x == y.
	basicSqrThreshold = 12 // see calibrate_test.go

	// Operands that are at least karatsubaSqrThreshold words long, but shorter
	// than toomSqrThreshold, are squared using the Karatsuba algorithm
	// optimized for x == y.
	karatsubaSqrThreshold = 80 // see calibrate_test.go

	// Operands that are shorter than karatsubaThreshold are multiplied using
	// "grade school" multiplication; for longer operands the Karatsuba algorithm
	// is used.
	karatsubaThreshold = 40 // see calibrate_test.go

	// Operands with at least toomThreshold words (toomSqrThreshold for
	// squaring) use Toom-Cook 3-way multiplication, which is O(n^1.465)
	// versus Karatsuba's O(n^1.585).
	toomThreshold    = 300 // see calibrate_test.go
	toomSqrThreshold = 800 // see calibrate_test.go

	// Operands with at least fftThreshold words use Schönhage–Strassen
	// multiplication based on a number-theoretic transform, which is
	// O(n log n log log n) and so eventually overtakes Toom-Cook.
	fftThreshold = 3000 // see calibrate_test.go
)

// mul sets z = x*y, using stk for temporary storage.
// The caller may pass stk == nil to request that mul obtain and release one itself.
func (z nat) mul(stk *stack, x, y nat) nat {
	m := len(x)
	n := len(y)

	switch {
	case m < n:
		return z.mul(stk, y, x)
	case m == 0 || n == 0:
		return z[:0]
	case n == 1:
		return z.mulAddWW(x, y[0], 0)
	}
	// m >= n > 1

	// determine if z can be reused
	if alias(z, x) || alias(z, y) {
		z = nil // z is an alias for x or y - cannot reuse
	}

	// use basic multiplication if the numbers are small
	if n < karatsubaThreshold {
		z = z.make(m + n)
		basicMul(z, x, y)
		return z.norm()
	}

	if n >= fftThreshold {
		return fftMul(z, x, y)
	}

	z = z.make(m + n)

	if stk == nil {
		stk = getStack()
		defer stk.free()
	}

	// Let x = x1:x0 where x0 is the same length as y.
	// Compute z = x0*y and then add in x1*y in sections
	// if needed.
	if n >= toomThreshold {
		toom3(stk, z[:2*n], x[:n], y)
	} else {
		karatsuba(stk, z[:2*n], x[:n], y)
	}

	if n < m {
		clear(z[2*n:])
		defer stk.restore(stk.save())
		t := stk.nat(2 * n)
		for i := n; i < m; i += n {
			t = t.mul(stk, x[i:min(i+n, len(x))], y)
			addTo(z[i:], t)
		}
	}

	return z.norm()
}

// sqr sets z = x*x, using stk for temporary storage.
// The caller may pass stk == nil to request that sqr obtain and release one itself.
func (z nat) sqr(stk *stack, x nat) nat {
	n := len(x)
	switch {
	case n == 0:
		return z[:0]
	case n == 1:
		d := x[0]
		z = z.make(2)
		z[1], z[0] = mulWW(d, d)
		return z.norm()
	}

	if alias(z, x) {
		z = nil // z is an alias for x - cannot reuse
	}

	if n < basicSqrThreshold && n < karatsubaSqrThreshold {
		z = z.make(2 * n)
		basicMul(z, x, x)
		return z.norm()
	}

	if n >= fftThreshold {
		return fftSqr(z, x)
	}

	z = z.make(2 * n)

	if stk == nil {
		stk = getStack()
		defer stk.free()
	}

	if n >= toomSqrThreshold {
		toom3Sqr(stk, z, x)
		return z.norm()
	}

	if n < karatsubaSqrThreshold {
		basicSqr(stk, z, x)
		return z.norm()
	}

	karatsubaSqr(stk, z, x)
	return z.norm()
}

// basicSqr sets z = x*x and is asymptotically faster than basicMul
// by about a factor of 2, but slower for small arguments due to overhead.
// Requirements: len(x) > 0, len(z) == 2*len(x)
// The (non-normalized) result is placed in z.
func basicSqr(stk *stack, z, x nat) {
	n := len(x)
	if n < basicSqrThreshold {
		basicMul(z, x, x)
		return
	}

	defer stk.restore(stk.save())
	t := stk.nat(2 * n)
	clear(t)
	z[1], z[0] = mulWW(x[0], x[0]) // the initial square
	for i := 1; i < n; i++ {
		d := x[i]
		// z collects the squares x[i] * x[i]
		z[2*i+1], z[2*i] = mulWW(d, d)
		// t collects the products x[i] * x[j] where j < i
		t[2*i] = addMulVVWW(t[i:2*i], t[i:2*i], x[0:i], d, 0)
	}
	t[2*n-1] = lshVU(t[1:2*n-1], t[1:2*n-1], 1) // double the j < i products
	addVV(z, z, t)                              // combine the result
}

// mulAddWW returns z = x*y + r.
func (z nat) mulAddWW(x nat, y, r Word) nat {
	m := len(x)
	if m == 0 || y == 0 {
		return z.setWord(r) // result is r
	}
	// m > 0

	z = z.make(m + 1)
	z[m] = mulAddVWW(z[0:m], x, y, r)

	return z.norm()
}

// basicMul multiplies x and y
// and leaves the result in z.
// The (non-normalized) result
// is at z[0 : len(x) + len(y)].
func basicMul(z, x, y nat) {
	clear(z[0 : len(x)+len(y)]) // initialize z
	for i, d := range y {
		if d != 0 {
			z[len(x)+i] = addMulVVWW(z[i:i+len(x)], z[i:i+len(x)], x, d, 0)
		}
	}
}

// karatsuba multiplies x and y,
// writing the (non-normalized) result to z.
// x and y must have the same length n,
// and z must have length twice that.
func karatsuba(stk *stack, z, x, y nat) {
	n := len(y)
	if len(x) != n || len(z) != 2*n {
		panic("bad karatsuba length")
	}

	// Fall back to basic algorithm if small enough.
	if n < karatsubaThreshold || n < 2 {
		basicMul(z, x, y)
		return
	}

	// Let the notation x1:x0 denote the nat (x1<<N)+x0 for some N,
	// and similarly z2:z1:z0 = (z2<<2N)+(z1<<N)+z0.
	//
	// (Note that z0, z1, z2 might be ≥ 2**N, in which case the high
	// bits of, say, z0 are being added to the low bits of z1 in this notation.)
	//
	// Karatsuba multiplication is based on the observation that
	//
	//	x1:x0 * y1:y0 = x1*y1:(x0*y1+y0*x1):x0*y0
	//	              = x1*y1:((x0-x1)*(y1-y0)+x1*y1+x0*y0):x0*y0
	//
	// The second form uses only three half-width multiplications
	// instead of the four that the straightforward first form does.
	//
	// We call the three pieces z0, z1, z2:
	//
	//	z0 = x0*y0
	//	z2 = x1*y1
	//	z1 = (x0-x1)*(y1-y0) + z0 + z2

	n2 := (n + 1) / 2
	x0, x1 := &Int{abs: x[:n2].norm()}, &Int{abs: x[n2:].norm()}
	y0, y1 := &Int{abs: y[:n2].norm()}, &Int{abs: y[n2:].norm()}
	z0 := &Int{abs: z[0 : 2*n2]}
	z2 := &Int{abs: z[2*n2:]}

	// Allocate temporary storage for z1; repurpose z0 to hold tx and ty.
	defer stk.restore(stk.save())
	z1 := &Int{abs: stk.nat(2*n2 + 1)}
	tx := &Int{abs: z[0:n2]}
	ty := &Int{abs: z[n2 : 2*n2]}

	tx.Sub(x0, x1)
	ty.Sub(y1, y0)
	z1.mul(stk, tx, ty)

	clear(z)
	z0.mul(stk, x0, y0)
	z2.mul(stk, x1, y1)
	z1.Add(z1, z0)
	z1.Add(z1, z2)
	addTo(z[n2:], z1.abs)

	// Debug mode: double-check answer and print trace on failure.
	const debug = false
	if debug {
		zz := make(nat, len(z))
		basicMul(zz, x, y)
		if z.cmp(zz) != 0 {
			// All the temps were aliased to z and gone. Recompute.
			z0 = new(Int)
			z0.mul(stk, x0, y0)
			tx = new(Int).Sub(x1, x0)
			ty = new(Int).Sub(y0, y1)
			z2 = new(Int)
			z2.mul(stk, x1, y1)
			print("karatsuba wrong\n")
			trace("x ", &Int{abs: x})
			trace("y ", &Int{abs: y})
			trace("z ", &Int{abs: z})
			trace("zz", &Int{abs: zz})
			trace("x0", x0)
			trace("x1", x1)
			trace("y0", y0)
			trace("y1", y1)
			trace("tx", tx)
			trace("ty", ty)
			trace("z0", z0)
			trace("z1", z1)
			trace("z2", z2)
			panic("karatsuba")
		}
	}
}

// karatsubaSqr squares x, writing the
// (non-normalized) result to z which
// must have length 2*len(x); it is
// analogous to [karatsuba] but can run
// faster knowing both multiplicands
// are the same value.
func karatsubaSqr(stk *stack, z, x nat) {
	n := len(x)
	if len(z) != 2*n {
		panic("bad karatsubaSqr length")
	}

	if n < karatsubaSqrThreshold || n < 2 {
		basicSqr(stk, z, x)
		return
	}

	// Recall that for karatsuba we want to compute:
	//
	//	x1:x0 * y1:y0 = x1y1:(x0y1+y0x1):x0y0
	//                = x1y1:((x0-x1)*(y1-y0)+x1y1+x0y0):x0y0
	//	              = z2:z1:z0
	// where:
	//
	//	z0 = x0y0
	//	z2 = x1y1
	//	z1 = (x0-x1)*(y1-y0) + z0 + z2
	//
	// When x = y, these simplify to:
	//
	//	z0 = x0²
	//	z2 = x1²
	//	z1 = z0 + z2 - (x0-x1)²

	n2 := (n + 1) / 2
	x0, x1 := &Int{abs: x[:n2].norm()}, &Int{abs: x[n2:].norm()}
	z0 := &Int{abs: z[0 : 2*n2]}
	z2 := &Int{abs: z[2*n2:]}

	// Allocate temporary storage for z1; repurpose z0 to hold tx.
	defer stk.restore(stk.save())
	z1 := &Int{abs: stk.nat(2*n2 + 1)}
	tx := &Int{abs: z[0:n2]}

	tx.Sub(x0, x1)
	z1.abs = z1.abs.sqr(stk, tx.abs)
	z1.neg = true

	clear(z)
	z0.abs = z0.abs.sqr(stk, x0.abs)
	z2.abs = z2.abs.sqr(stk, x1.abs)
	z1.Add(z1, z0)
	z1.Add(z1, z2)
	addTo(z[n2:], z1.abs)

	// Debug mode: double-check answer and print trace on failure.
	const debug = false
	if debug {
		zz := make(nat, len(z))
		basicSqr(stk, zz, x)
		if z.cmp(zz) != 0 {
			// All the temps were aliased to z and gone. Recompute.
			tx = new(Int).Sub(x0, x1)
			z0 = new(Int).Mul(x0, x0)
			z2 = new(Int).Mul(x1, x1)
			z1 = new(Int).Mul(tx, tx)
			z1.Neg(z1)
			z1.Add(z1, z0)
			z1.Add(z1, z2)
			print("karatsubaSqr wrong\n")
			trace("x ", &Int{abs: x})
			trace("z ", &Int{abs: z})
			trace("zz", &Int{abs: zz})
			trace("x0", x0)
			trace("x1", x1)
			trace("z0", z0)
			trace("z1", z1)
			trace("z2", z2)
			panic("karatsubaSqr")
		}
	}
}

// toom3 multiplies x and y using Toom-Cook
// 3-way multiplication, writing the non-
// normalized result to z.
//
// x and y must have the same length n, and
// z must have length 2*n.
func toom3(stk *stack, z, x, y nat) {
	// TODO(nealpatel): Add more algorithmic
	// details inline?
	yn := len(y)
	if len(x) != yn || len(z) != 2*yn {
		panic("bad toom3 length")
	}

	if yn < toomThreshold || yn < 3 {
		karatsuba(stk, z, x, y)
		return
	}

	n3 := (yn + 2) / 3

	x0 := &Int{abs: x[:n3].norm()}
	x1 := &Int{abs: x[n3:min(2*n3, yn)].norm()}
	x2 := &Int{abs: x[min(2*n3, yn):].norm()}
	y0 := &Int{abs: y[:n3].norm()}
	y1 := &Int{abs: y[n3:min(2*n3, yn)].norm()}
	y2 := &Int{abs: y[min(2*n3, yn):].norm()}

	defer stk.restore(stk.save())

	// Evaluate at [0, 1, −1, 2, ∞].
	// All evaluation temporaries use
	// stack-allocated Int wrappers
	// around stk.nat buffers so they
	// don't escape to the heap.
	en := n3 + 2

	p1 := &Int{abs: stk.nat(en)}
	p1.Add(x0, x2)
	pm1 := &Int{abs: stk.nat(en)}
	pm1.Set(p1)
	p1.Add(p1, x1)
	pm1.Sub(pm1, x1)

	p2 := &Int{abs: stk.nat(en)}
	p2.Add(x2, x2)
	p2.Add(p2, x1)
	p2.Add(p2, p2)
	p2.Add(p2, x0)

	q1 := &Int{abs: stk.nat(en)}
	q1.Add(y0, y2)
	qm1 := &Int{abs: stk.nat(en)}
	qm1.Set(q1)
	q1.Add(q1, y1)
	qm1.Sub(qm1, y1)

	q2 := &Int{abs: stk.nat(en)}
	q2.Add(y2, y2)
	q2.Add(q2, y1)
	q2.Add(q2, q2)
	q2.Add(q2, y0)

	// Five recursive multiplications.
	wn := 2 * (en + 1)
	w0 := &Int{abs: stk.nat(wn)}
	w0.mul(stk, x0, y0)
	w1 := &Int{abs: stk.nat(wn)}
	w1.mul(stk, p1, q1)
	wm1 := &Int{abs: stk.nat(wn)}
	wm1.mul(stk, pm1, qm1)
	w2 := &Int{abs: stk.nat(wn)}
	w2.mul(stk, p2, q2)
	winf := &Int{abs: stk.nat(wn)}
	winf.mul(stk, x2, y2)

	// Interpolation.
	//   r0 = w0
	//   r4 = w∞
	//   r1 = (w1 − w₋₁) / 2
	//   r2 = (w1 + w₋₁) / 2 − w0
	//   r3 = ((w2 − w0)/2 − r1 − 2*r2) / 3 − 2*r4
	//   r1 = r1 − r3
	//   r2 = r2 − r4
	r0 := w0
	r4 := winf
	t := &Int{abs: stk.nat(wn)}

	r1 := &Int{abs: stk.nat(wn)}
	r1.Sub(w1, wm1)
	r1.abs = r1.abs.rsh(r1.abs, 1)

	r2 := &Int{abs: stk.nat(wn)}
	r2.Add(w1, wm1)
	r2.abs = r2.abs.rsh(r2.abs, 1)
	r2.Sub(r2, w0)

	r3 := &Int{abs: stk.nat(wn)}
	r3.Sub(w2, w0)
	r3.abs = r3.abs.rsh(r3.abs, 1)
	r3.Sub(r3, r1)
	t.Lsh(r2, 1)
	r3.Sub(r3, t)
	r3.abs, _ = r3.abs.divW(r3.abs, 3) // exact division by 3
	t.Lsh(r4, 1)
	r3.Sub(r3, t)

	r1.Sub(r1, r3)
	r2.Sub(r2, r4)

	// Compose: z = r0 + r1*B + r2*B² + r3*B³ + r4*B⁴, B = 2^(n3*_W).
	clear(z)
	addTo(z, r0.abs)
	addTo(z[n3:], r1.abs)
	addTo(z[2*n3:], r2.abs)
	addTo(z[3*n3:], r3.abs)
	addTo(z[4*n3:], r4.abs)
}

// toom3Sqr squares x using Toom-Cook
// 3-way, writing the non-normalized
// result to z.
//
// z must have length 2*len(x).
func toom3Sqr(stk *stack, z, x nat) {
	n := len(x)
	if len(z) != 2*n {
		panic("bad toom3Sqr length")
	}

	if n < toomSqrThreshold || n < 3 {
		karatsubaSqr(stk, z, x)
		return
	}

	n3 := (n + 2) / 3

	x0 := &Int{abs: x[:n3].norm()}
	x1 := &Int{abs: x[n3:min(2*n3, n)].norm()}
	x2 := &Int{abs: x[min(2*n3, n):].norm()}

	defer stk.restore(stk.save())

	en := n3 + 2
	p1 := &Int{abs: stk.nat(en)}
	p1.Add(x0, x2)
	pm1 := &Int{abs: stk.nat(en)}
	pm1.Set(p1)
	p1.Add(p1, x1)
	pm1.Sub(pm1, x1)

	p2 := &Int{abs: stk.nat(en)}
	p2.Add(x2, x2)
	p2.Add(p2, x1)
	p2.Add(p2, p2)
	p2.Add(p2, x0)

	// Five recursive squarings.
	wn := 2 * (en + 1)
	w0 := &Int{abs: stk.nat(wn)}
	w0.abs = w0.abs.sqr(stk, x0.abs)
	w0.neg = false
	w1 := &Int{abs: stk.nat(wn)}
	w1.abs = w1.abs.sqr(stk, p1.abs)
	w1.neg = false
	wm1 := &Int{abs: stk.nat(wn)}
	wm1.abs = wm1.abs.sqr(stk, pm1.abs)
	wm1.neg = false
	w2 := &Int{abs: stk.nat(wn)}
	w2.abs = w2.abs.sqr(stk, p2.abs)
	w2.neg = false
	winf := &Int{abs: stk.nat(wn)}
	winf.abs = winf.abs.sqr(stk, x2.abs)
	winf.neg = false

	r0 := w0
	r4 := winf
	t := &Int{abs: stk.nat(wn)}

	r1 := &Int{abs: stk.nat(wn)}
	r1.Sub(w1, wm1)
	r1.abs = r1.abs.rsh(r1.abs, 1)

	r2 := &Int{abs: stk.nat(wn)}
	r2.Add(w1, wm1)
	r2.abs = r2.abs.rsh(r2.abs, 1)
	r2.Sub(r2, w0)

	r3 := &Int{abs: stk.nat(wn)}
	r3.Sub(w2, w0)
	r3.abs = r3.abs.rsh(r3.abs, 1)
	r3.Sub(r3, r1)
	t.Lsh(r2, 1)
	r3.Sub(r3, t)
	r3.abs, _ = r3.abs.divW(r3.abs, 3)
	t.Lsh(r4, 1)
	r3.Sub(r3, t)

	r1.Sub(r1, r3)
	r2.Sub(r2, r4)

	clear(z)
	addTo(z, r0.abs)
	addTo(z[n3:], r1.abs)
	addTo(z[2*n3:], r2.abs)
	addTo(z[3*n3:], r3.abs)
	addTo(z[4*n3:], r4.abs)
}

// fftMul computes z = x * y using
// the Schönhage-Strassen algorithm.
//
// fftMul panics if len(x) < len(y).
func fftMul(z, x, y nat) nat {
	xn, yn := len(x), len(y)
	if xn < yn {
		panic("bad schönhage-strassen length")
	}

	stk := getStack()
	defer stk.free()
	defer stk.restore(stk.save())

	// The √2 trick. We split into chunks = 2^k pieces and convolve them in the Fermat
	// ring Z/(2^N+1)Z, N = nprime·_W. The transform root is a power of √2 (a 4N-th root
	// of unity) rather than only a power of 2 (a 2N-th root), which lets the ring be
	// sized so that N is a multiple of only chunks/4 instead of chunks. That smaller
	// ring is what the √2 trick buys: relative to padding out to 2^(k+1) chunks with a
	// √2-free transform, it does ~half as many point multiplications, each on a ring
	// that is only modestly larger. See [fermatShiftHalfBuf] and [nttBuf].
	k := fftK(xn + yn)
	chunks := 1 << k
	pn := ((xn + yn + chunks - 1) / chunks) * chunks
	l := pn / chunks
	m := pn * _W / chunks
	// N = nprime·_W must be ≥ 2m+k+2 (to hold a convolution coefficient) and a multiple
	// of max(chunks/4, _W) so that the half-unit twiddle step 4N/chunks is an integer.
	maxlk := max(chunks/4, _W)
	nprime := ((2*m + k + 2 + maxlk - 1) / maxlk) * maxlk / _W
	np1 := nprime + 1

	a := stk.nat(chunks * np1)
	clear(a)
	b := stk.nat(chunks * np1)
	clear(b)

	for i := range chunks {
		start := i * l
		if start < len(x) {
			end := min(start+l, len(x))
			copy(a[i*np1:(i+1)*np1], x[start:end])
		}
		if start < len(y) {
			end := min(start+l, len(y))
			copy(b[i*np1:(i+1)*np1], y[start:end])
		}
	}

	tmp := stk.nat(np1)
	u := stk.nat(np1)
	hi := stk.nat(nprime)
	lo := stk.nat(np1)

	nttBuf(a, chunks, np1, k, false, tmp, u, hi, lo)
	nttBuf(b, chunks, np1, k, false, tmp, u, hi, lo)

	tp := stk.nat(2 * nprime)
	for i := range chunks {
		fermatPointwiseMul(stk, a[i*np1:(i+1)*np1], b[i*np1:(i+1)*np1], nprime, tp)
	}

	nttBuf(a, chunks, np1, k, true, tmp, u, hi, lo)

	for i := range chunks {
		fermatDivK(b[i*np1:(i+1)*np1], a[i*np1:(i+1)*np1], uint(k), nprime)
		fermatNormalize(b[i*np1:(i+1)*np1], nprime)
	}

	pla := l*(chunks-1) + np1
	p := a[:pla]
	clear(p)

	for i := chunks - 1; i >= 0; i-- {
		off := i * l
		t := p[off:]
		if addVV(t[:np1], t[:np1], b[i*np1:i*np1+np1]) != 0 {
			addVW(t[np1:pla-off], t[np1:pla-off], 1)
		}
	}

	z = z.make(xn + yn)
	copy(z, p[:min(len(p), len(z))])
	return z.norm()
}

// fftSqr computes z = x*x using a
// single forward NTT and pointwise
// squaring.
func fftSqr(z, x nat) nat {
	xn := len(x)

	stk := getStack()
	defer stk.free()
	defer stk.restore(stk.save())

	// See [fftMul] for the √2 trick and the choice of k and maxlk.
	k := fftK(2 * xn)
	chunks := 1 << k
	pn := ((2*xn + chunks - 1) / chunks) * chunks
	l := pn / chunks
	m := pn * _W / chunks
	maxlk := max(chunks/4, _W)
	nprime := ((2*m + k + 2 + maxlk - 1) / maxlk) * maxlk / _W
	np1 := nprime + 1

	a := stk.nat(chunks * np1)
	clear(a)

	for i := range chunks {
		start := i * l
		if start < xn {
			end := min(start+l, xn)
			copy(a[i*np1:(i+1)*np1], x[start:end])
		}
	}

	tmp := stk.nat(np1)
	u := stk.nat(np1)
	hi := stk.nat(nprime)
	lo := stk.nat(np1)

	nttBuf(a, chunks, np1, k, false, tmp, u, hi, lo)

	tp := stk.nat(2 * nprime)
	for i := range chunks {
		fermatPointwiseSqr(stk, a[i*np1:(i+1)*np1], nprime, tp)
	}

	nttBuf(a, chunks, np1, k, true, tmp, u, hi, lo)

	pla := l*(chunks-1) + np1
	p := stk.nat(pla)
	clear(p)
	for i := chunks - 1; i >= 0; i-- {
		fermatDivK(tmp, a[i*np1:(i+1)*np1], uint(k), nprime)
		fermatNormalize(tmp, nprime)
		off := i * l
		t := p[off:]
		if addVV(t[:np1], t[:np1], tmp[:np1]) != 0 {
			addVW(t[np1:pla-off], t[np1:pla-off], 1)
		}
	}

	z = z.make(2 * xn)
	copy(z, p[:min(len(p), len(z))])
	return z.norm()
}

// fftK returns the FFT size k for
// a product of n words. 2^k is the
// number of chunks; each chunk has
// n/2^k words.
func fftK(n int) int {
	switch {
	case n < 4000:
		return 6
	case n < 8000:
		return 7
	case n < 16000:
		return 8
	case n < 32000:
		return 9
	case n < 64000:
		return 10
	case n < 256000:
		return 11
	case n < 1024000:
		return 12
	default:
		return 13
	}
}

// ifmt returns the debug
// formatting x as 0xHEX.
func ifmt(x *Int) string {
	neg, s, t := "", x.Text(16), ""
	if s == "" { // happens for denormalized zero
		s = "0x0"
	}
	if s[0] == '-' {
		neg, s = "-", s[1:]
	}

	// Add _ between words.
	const D = _W / 4 // digits per chunk
	for len(s) > D {
		s, t = s[:len(s)-D], s[len(s)-D:]+"_"+t
	}
	return neg + s + t
}

// trace prints a single debug value.
func trace(name string, x *Int) {
	print(name, "=", ifmt(x), "\n")
}
