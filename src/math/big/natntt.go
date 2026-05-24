// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Number-theoretic transform (NTT) over the Fermat ring Z/(2^N+1)Z.
//
// Uses an iterative Cooley-Tukey NTT whose roots of unity are powers of √2.
// Powers of two (the 2N-th roots of unity) act by a plain bit shift; the √2
// trick adds the 4N-th roots of unity, whose odd powers cost one extra shift
// and subtraction (see [fermatShiftHalfBuf]). Using √2 lets a product of a
// given size be transformed in a smaller ring than a shift-only transform of
// twice the length would require.
//
// All operations work in Z/(2^(n*_W)+1)Z. Elements are stored in
// n+1 words where z[n] ∈ {0,1}. When z[n]=1, z[:n] must be zero
// (representing 2^(n*_W), which is −1 in the ring).
//
// The key identity: 2^(n*_W) ≡ −1 mod (2^(n*_W)+1), so 2 is a 2N-th root of
// unity and √2 = 2^(3N/4) − 2^(N/4) (when 4 | N) is a 4N-th root of unity.
//
// References:
//   - A. Schönhage and V. Strassen, "Schnelle Multiplikation großer Zahlen"
//     (Fast multiplication of large numbers), Computing 7 (1971), 281–292.
//   - The √2 trick follows GMP's mpn_mul_fft (mul_fft.c), which uses
//     √2 = 2^(3N/4) − 2^(N/4) as a 4N-th root of unity in Z/(2^N+1)Z.

package big

// fermatNormalize ensures z represents
// a canonical element of the Fermat ring:
// z[n] ∈ {0,1} and if z[n]=1 then z[:n]=0
func fermatNormalize(z nat, n int) {
	for z[n] > 1 {
		z[n]--
		if subVW(z[:n], z[:n], 1) != 0 {
			z[n]--
		}
	}
	if z[n] == 1 {
		for i := 0; i < n; i++ {
			if z[i] != 0 {
				z[n] = 0
				subVW(z[:n], z[:n], 1)
				return
			}
		}
	}
}

// fermatDivK computes z = x / 2^k mod (2^(n*_W)+1), where k < _W.
//
// Identity: x·2^(-k) ≡ (x >> k) - (x mod 2^k)·2^(N-k) where N = n·_W.
func fermatDivK(z, x nat, k uint, n int) {
	N := uint(n) * _W
	r := x[0] & (1<<k - 1)

	rshVU(z[:n], x[:n], k)
	if x[n] != 0 {
		z[n-1] |= 1 << (_W - k)
	}
	z[n] = 0

	if r == 0 {
		return
	}

	// Subtract r << (N-k) from z. This places the k-bit value r
	// at bit position (N-k), spanning at most 2 words.
	wpos := (N - k) / _W
	bpos := (N - k) % _W
	lo := r << bpos
	if subVW(z[wpos:n], z[wpos:n], lo) != 0 {
		z[n] = addVW(z[:n], z[:n], 1)
	}
}

// fermatAdd computes z = (x + y) mod (2^(n*_W)+1).
func fermatAdd(z, x, y nat, n int) {
	c := x[n] + y[n] + addVV(z[:n], x[:n], y[:n])
	z[n] = 0
	if c == 0 {
		return
	}
	if subVW(z[:n], z[:n], c) != 0 {
		z[n] = addVW(z[:n], z[:n], 1)
	}
}

// fermatSub computes z = (x - y) mod (2^(n*_W)+1).
func fermatSub(z, x, y nat, n int) {
	borrow := subVV(z[:n], x[:n], y[:n])
	z[n] = 0
	pos := x[n]
	neg := y[n] + borrow
	if pos >= neg {
		d := pos - neg
		if d != 0 {
			if subVW(z[:n], z[:n], d) != 0 {
				z[n] = addVW(z[:n], z[:n], 1)
			}
		}
	} else {
		d := neg - pos
		if addVW(z[:n], z[:n], d) != 0 {
			if z[0] == 0 {
				z[n] = 1
			} else {
				z[0] = 0
			}
		}
	}
}

// fermatShiftBuf computes z = x*2^s mod (2^(n*_W)+1).
func fermatShiftBuf(z, x nat, s int, n int, hi nat) {
	N := n * _W
	s = ((s % (2 * N)) + 2*N) % (2 * N)
	if s == 0 {
		copy(z[:n+1], x[:n+1])
		return
	}

	neg := false
	if s >= N {
		s -= N
		neg = true
	}

	m := s / _W
	r := uint(s % _W)

	clear(z[:n+1])
	clear(hi[:n])

	var loCarry Word
	if n-m > 0 {
		if r == 0 {
			copy(z[m:n], x[:n-m])
		} else {
			loCarry = lshVU(z[m:n], x[:n-m], r)
		}
	}

	if m > 0 {
		if r == 0 {
			copy(hi[:m], x[n-m:n])
		} else {
			hi[m] = lshVU(hi[:m], x[n-m:n], r)
		}
	}
	if loCarry != 0 {
		hi[0] |= loCarry
	}

	if x[n] != 0 {
		if r == 0 {
			addVW(hi[m:], hi[m:], 1)
		} else {
			addVW(hi[m:], hi[m:], Word(1)<<r)
		}
	}

	z[n] = 0
	if !neg {
		if subVV(z[:n], z[:n], hi) != 0 {
			z[n] = addVW(z[:n], z[:n], 1)
		}
	} else {
		if subVV(z[:n], hi, z[:n]) != 0 {
			z[n] = addVW(z[:n], z[:n], 1)
		}
	}
}

// fermatShiftHalfBuf computes z = x·2^(h/2) mod (2^(n·_W)+1), where the exponent h
// is measured in half-units of √2 = 2^(1/2). This is the √2 trick: it lets the NTT
// use a transform whose root is a 4N-th root of unity (2^(h/2)) rather than only a
// 2N-th root (2^s), which in turn permits a smaller ring for a given product size.
//
// When h is even the multiplier is the ordinary power of two 2^(h/2), so this is just
// [fermatShiftBuf] with shift h/2. When h is odd the multiplier is 2^((h−1)/2)·√2,
// computed from the closed form √2 = 2^(3N/4) − 2^(N/4) (valid because N = n·_W is a
// multiple of 4): with b = h/2,
//
//	z = x·2^(b+3N/4) − x·2^(b+N/4)  (mod 2^N+1).
//
// hi (n words) and lo (n+1 words) are caller-provided scratch.
func fermatShiftHalfBuf(z, x nat, h int, n int, hi, lo nat) {
	N := n * _W
	h = ((h % (4 * N)) + 4*N) % (4 * N)
	if h&1 == 0 {
		fermatShiftBuf(z, x, h>>1, n, hi)
		return
	}
	// √2 factor: multiplier = 2^(b+3N/4) − 2^(b+N/4), b = h>>1.
	b := h >> 1
	fermatShiftBuf(z, x, b+3*N/4, n, hi)
	fermatShiftBuf(lo, x, b+N/4, n, hi)
	fermatSub(z, z, lo, n)
}

func bitReverse(x, k int) int {
	r := 0
	for i := 0; i < k; i++ {
		r = (r << 1) | (x & 1)
		x >>= 1
	}
	return r
}

func bitReversePermute(buf nat, chunks, np1 int, k int, scratch nat) {
	for i := 0; i < chunks; i++ {
		j := bitReverse(i, k)
		if i < j {
			bi := buf[i*np1 : (i+1)*np1]
			bj := buf[j*np1 : (j+1)*np1]
			copy(scratch[:np1], bi)
			copy(bi, bj)
			copy(bj, scratch[:np1])
		}
	}
}

// ntt performs an in-place iterative NTT.
func ntt(buf nat, chunks, np1 int, k int, inverse bool) {
	stk := getStack()
	defer stk.free()
	defer stk.restore(stk.save())
	n := np1 - 1
	tmp := stk.nat(n + 1)
	u := stk.nat(n + 1)
	hi := stk.nat(n)
	lo := stk.nat(n + 1)
	nttBuf(buf, chunks, np1, k, inverse, tmp, u, hi, lo)
}

// nttBuf is ntt with caller-provided scratch buffers.
//
// Twiddle exponents are counted in half-units of √2 = 2^(1/2) and applied with
// [fermatShiftHalfBuf]: the per-stage step is 4·nbits/size (twice the value it would
// have in whole 2^1 units). This is the √2 trick. It is exact whenever 4·nbits/size is
// an integer for every stage, i.e. when nbits is a multiple of chunks/4; the callers
// size the ring (nprime) so this holds. When the resulting step is even the multiplier
// is a plain power of two and the transform is identical to a √2-free NTT; the odd
// steps are where √2 genuinely participates.
func nttBuf(buf nat, chunks, np1 int, k int, inverse bool, tmp, u, hi, lo nat) {
	n := np1 - 1
	nbits := n * _W

	bitReversePermute(buf, chunks, np1, k, tmp)

	for s := 1; s <= k; s++ {
		half := 1 << (s - 1)
		size := 1 << s
		step := 4 * nbits / size

		for j := 0; j < chunks; j += size {
			for r := 0; r < half; r++ {
				tw := r * step
				if inverse && r > 0 {
					tw = 4*nbits - tw
				}

				c0 := buf[(j+r)*np1 : (j+r+1)*np1]
				c1 := buf[(j+r+half)*np1 : (j+r+half+1)*np1]
				fermatShiftHalfBuf(tmp, c1, tw, n, hi, lo)
				copy(u[:n+1], c0[:n+1])
				fermatAdd(c0, u, tmp, n)
				fermatSub(c1, u, tmp, n)
			}
		}
	}
}

// fermatPointwiseSqr computes a = a*a mod (2^(n*_W)+1).
// a has n+1 words. stk and tp (2n words) are scratch.
func fermatPointwiseSqr(stk *stack, a nat, n int, tp nat) {
	defer stk.restore(stk.save())
	tp = tp[:2*n].sqr(stk, a[:n])
	tp = tp[:2*n]

	if a[n] != 0 {
		cc := addVV(tp[n:2*n], tp[n:2*n], a[:n])
		cc += addVV(tp[n:2*n], tp[n:2*n], a[:n]) + 1
		if cc != 0 {
			addVW(tp[:2*n], tp[:2*n], cc)
		}
	}

	a[n] = 0
	if subVV(a[:n], tp[:n], tp[n:2*n]) != 0 {
		a[n] = addVW(a[:n], a[:n], 1)
	}
}

// fermatPointwiseMul computes a = a*b mod (2^(n*_W)+1).
// a and b have n+1 words. stk and tp (2n words) are scratch.
func fermatPointwiseMul(stk *stack, a, b nat, n int, tp nat) {
	defer stk.restore(stk.save())
	tp = tp[:2*n].mul(stk, a[:n], b[:n])
	tp = tp[:2*n]

	var cc Word
	if a[n] != 0 {
		cc = addVV(tp[n:2*n], tp[n:2*n], b[:n])
	}
	if b[n] != 0 {
		cc += addVV(tp[n:2*n], tp[n:2*n], a[:n]) + a[n]
	}
	if cc != 0 {
		addVW(tp[:2*n], tp[:2*n], cc)
	}

	a[n] = 0
	if subVV(a[:n], tp[:n], tp[n:2*n]) != 0 {
		a[n] = addVW(a[:n], a[:n], 1)
	}
}
