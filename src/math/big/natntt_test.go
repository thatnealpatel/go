// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package big

import (
	"fmt"
	"testing"
)

// TODO(nealpatel) Some of this likely does not
// need to be checked into the final implementation?

func testFermatMod(n int) *Int {
	m := new(Int).Lsh(NewInt(1), uint(n)*_W)
	return m.Add(m, NewInt(1))
}

func testRefFermatAdd(x, y nat, n int) nat {
	mod := testFermatMod(n)
	r := new(Int).Add(&Int{abs: nat(nil).set(x[:n+1])}, &Int{abs: nat(nil).set(y[:n+1])})
	r.Mod(r, mod)
	z := make(nat, n+1)
	copy(z, r.abs)
	return z
}

func testRefFermatSub(x, y nat, n int) nat {
	mod := testFermatMod(n)
	r := new(Int).Sub(&Int{abs: nat(nil).set(x[:n+1])}, &Int{abs: nat(nil).set(y[:n+1])})
	r.Mod(r, mod)
	z := make(nat, n+1)
	copy(z, r.abs)
	return z
}

func testRefFermatShift(x nat, s int, n int) nat {
	mod := testFermatMod(n)
	xi := &Int{abs: nat(nil).set(x[:n+1])}
	pow2 := new(Int).Lsh(NewInt(1), uint(s))
	r := new(Int).Mul(xi, pow2)
	r.Mod(r, mod)
	z := make(nat, n+1)
	copy(z, r.abs)
	return z
}

func fermatEqual(x, y nat, n int) bool {
	mod := testFermatMod(n)
	xi := new(Int)
	xi.abs = nat(nil).set(x[:n+1])
	xi.Mod(xi, mod)
	yi := new(Int)
	yi.abs = nat(nil).set(y[:n+1])
	yi.Mod(yi, mod)
	return xi.Cmp(yi) == 0
}

func rndFermat(n int) nat {
	x := rndNat(n)
	z := make(nat, n+1)
	copy(z, x)
	return z
}

func TestFermatAdd(t *testing.T) {
	for _, n := range []int{1, 2, 4, 8} {
		t.Run(fmt.Sprintf("n=%d", n), func(t *testing.T) {
			zero := make(nat, n+1)

			t.Run("Identity", func(t *testing.T) {
				x := rndFermat(n)
				got := make(nat, n+1)
				fermatAdd(got, x, zero, n)
				if !fermatEqual(got, x, n) {
					t.Fatalf("x+0 ≠ x\ngot  %v\nwant %v", got, x)
				}
			})

			t.Run("Commutativity", func(t *testing.T) {
				x := rndFermat(n)
				y := rndFermat(n)
				xy := make(nat, n+1)
				yx := make(nat, n+1)
				fermatAdd(xy, x, y, n)
				fermatAdd(yx, y, x, n)
				if !fermatEqual(xy, yx, n) {
					t.Fatal("x+y ≠ y+x")
				}
			})

			t.Run("Random", func(t *testing.T) {
				for range 100 {
					a := rndFermat(n)
					b := rndFermat(n)
					got := make(nat, n+1)
					fermatAdd(got, a, b, n)
					want := testRefFermatAdd(a, b, n)
					if !fermatEqual(got, want, n) {
						t.Fatalf("fermatAdd mismatch\na=%v\nb=%v\ngot  %v\nwant %v", a, b, got, want)
					}
				}
			})
		})
	}
}

func TestFermatSub(t *testing.T) {
	for _, n := range []int{1, 2, 4, 8} {
		t.Run(fmt.Sprintf("n=%d", n), func(t *testing.T) {
			zero := make(nat, n+1)

			t.Run("Identity", func(t *testing.T) {
				x := rndFermat(n)
				got := make(nat, n+1)
				fermatSub(got, x, zero, n)
				if !fermatEqual(got, x, n) {
					t.Fatalf("x-0 ≠ x\ngot  %v\nwant %v", got, x)
				}
			})

			t.Run("SelfSubtraction", func(t *testing.T) {
				x := rndFermat(n)
				got := make(nat, n+1)
				fermatSub(got, x, x, n)
				if !fermatEqual(got, zero, n) {
					t.Fatalf("x-x ≠ 0\ngot %v", got)
				}
			})

			t.Run("RoundTrip", func(t *testing.T) {
				for range 50 {
					a := rndFermat(n)
					b := rndFermat(n)
					diff := make(nat, n+1)
					sum := make(nat, n+1)
					fermatSub(diff, a, b, n)
					fermatAdd(sum, diff, b, n)
					if !fermatEqual(sum, a, n) {
						t.Fatalf("(a-b)+b ≠ a\na=%v\nb=%v\nsum=%v", a, b, sum)
					}
				}
			})

			t.Run("Random", func(t *testing.T) {
				for range 100 {
					a := rndFermat(n)
					b := rndFermat(n)
					got := make(nat, n+1)
					fermatSub(got, a, b, n)
					want := testRefFermatSub(a, b, n)
					if !fermatEqual(got, want, n) {
						t.Fatalf("fermatSub mismatch\na=%v\nb=%v\ngot  %v\nwant %v", a, b, got, want)
					}
				}
			})

			t.Run("Overflow", func(t *testing.T) {
				// x = 2^N-1 (all ones), y = 2^N (the element -1).
				// x - y = (2^N-1) - (-1) = 2^N in the ring.
				x := make(nat, n+1)
				for i := range n {
					x[i] = _M
				}
				y := make(nat, n+1)
				y[n] = 1

				got := make(nat, n+1)
				fermatSub(got, x, y, n)
				want := testRefFermatSub(x, y, n)
				if !fermatEqual(got, want, n) {
					t.Fatalf("fermatSub overflow case 1\nx=%v\ny=%v\ngot  %v\nwant %v", x, y, got, want)
				}

				// x = 2^N-1 (all ones), y = [1, 1] (value 2^N+1 ≡ 0).
				// Non-canonical y triggers d=2 path.
				// x - y = (2^N-1) - 0 = 2^N-1.
				y2 := make(nat, n+1)
				y2[0] = 1
				y2[n] = 1

				fermatSub(got, x, y2, n)
				want = testRefFermatSub(x, y2, n)
				if !fermatEqual(got, want, n) {
					t.Fatalf("fermatSub overflow case 2\nx=%v\ny=%v\ngot  %v\nwant %v", x, y2, got, want)
				}
			})

			t.Run("ElseCarry", func(t *testing.T) {
				// Exercise the addVW carry path in the else
				// branch of fermatSub, where neg > pos and
				// z[:n]+d overflows n words.
				//
				// d=1: x=[max,0], y=[0,1]. subVV gives max,
				// borrow=0, neg=1, pos=0, addVW(max,1) carries.
				x1 := make(nat, n+1)
				for i := range n {
					x1[i] = _M
				}
				y1 := make(nat, n+1)
				y1[n] = 1

				got := make(nat, n+1)
				fermatSub(got, x1, y1, n)
				want := testRefFermatSub(x1, y1, n)
				if !fermatEqual(got, want, n) {
					t.Fatalf("else carry d=1\nx=%v\ny=%v\ngot  %v\nwant %v", x1, y1, got, want)
				}

				// d=2: x=[max-1,0], y=[0,1]. subVV gives
				// max-1, borrow=0, but we need borrow=1 too.
				// Use x=[0,0], y=[1,1] instead:
				// subVV(0,1) borrows → z=max, borrow=1,
				// neg=1+1=2, pos=0, d=2, addVW(max,2) carries.
				x2 := make(nat, n+1)
				y2 := make(nat, n+1)
				y2[0] = 1
				y2[n] = 1

				fermatSub(got, x2, y2, n)
				want = testRefFermatSub(x2, y2, n)
				if !fermatEqual(got, want, n) {
					t.Fatalf("else carry d=2\nx=%v\ny=%v\ngot  %v\nwant %v", x2, y2, got, want)
				}

				// d=2 with nonzero z[0] post-carry:
				// x=[1,0], y=[2,1]. subVV(1,2) borrows →
				// z=max, borrow=1, neg=2, pos=0, d=2,
				// addVW(max,2) = 1 with carry.
				x3 := make(nat, n+1)
				x3[0] = 1
				y3 := make(nat, n+1)
				y3[0] = 2
				y3[n] = 1

				fermatSub(got, x3, y3, n)
				want = testRefFermatSub(x3, y3, n)
				if !fermatEqual(got, want, n) {
					t.Fatalf("else carry d=2 nonzero z[0]\nx=%v\ny=%v\ngot  %v\nwant %v", x3, y3, got, want)
				}
			})
		})
	}
}

func TestBitReversePermute(t *testing.T) {
	t.Run("Known", func(t *testing.T) {
		// k=3: input indices [0,1,2,3,4,5,6,7] → [0,4,2,6,1,5,3,7]
		want := []int{0, 4, 2, 6, 1, 5, 3, 7}
		buf := make(nat, 8)
		for i := range buf {
			buf[i] = Word(i)
		}
		scratch := make(nat, 1)
		bitReversePermute(buf, 8, 1, 3, scratch)
		for i, w := range want {
			if buf[i] != Word(w) {
				t.Errorf("position %d: got %v, want %d", i, buf[i], w)
			}
		}
	})

	t.Run("SelfInverse", func(t *testing.T) {
		for k := 1; k <= 5; k++ {
			K := 1 << k
			buf := make(nat, K)
			for i := range buf {
				buf[i] = Word(i)
			}
			scratch := make(nat, 1)
			bitReversePermute(buf, K, 1, k, scratch)
			bitReversePermute(buf, K, 1, k, scratch)
			for i := range buf {
				if buf[i] != Word(i) {
					t.Errorf("k=%d, position %d: double permutation failed: got %v", k, i, buf[i])
				}
			}
		}
	})
}

func TestNTTRoundTrip(t *testing.T) {
	// For each k, verify that forward NTT followed by inverse NTT
	// and division by K recovers the original coefficients.
	//
	// n (words per coeff) must satisfy: n·_W is divisible by 2^k.
	// Using n=4 (N'=256 bits) supports k up to 8 on 64-bit.
	for _, k := range []int{1, 2, 3, 4, 5} {
		t.Run(fmt.Sprintf("k=%d", k), func(t *testing.T) {
			K := 1 << k
			n := 4
			np1 := n + 1

			orig := make([]nat, K)
			buf := make(nat, K*np1)
			for i := range K {
				orig[i] = rndFermat(n)
				copy(buf[i*np1:(i+1)*np1], orig[i])
			}

			ntt(buf, K, np1, k, false)
			ntt(buf, K, np1, k, true)

			// After forward+inverse, each coeff is K times the original.
			// Divide by K = 2^k: multiply by 2^(2·n·_W - k) in the Fermat ring.
			tmp := make(nat, n+1)
			hi := make(nat, n)
			for i := range K {
				coeff := buf[i*np1 : (i+1)*np1]
				fermatShiftBuf(tmp, coeff, 2*n*_W-k, n, hi)
				copy(coeff, tmp)
				fermatNormalize(coeff, n)
			}

			for i := range K {
				coeff := buf[i*np1 : (i+1)*np1]
				if !fermatEqual(coeff, orig[i], n) {
					t.Fatalf("coeff[%d] mismatch after round-trip\ngot  %v\nwant %v", i, coeff, orig[i])
				}
			}
		})
	}
}

func TestFermatShift(t *testing.T) {
	for _, n := range []int{1, 2, 4, 8} {
		t.Run(fmt.Sprintf("n=%d", n), func(t *testing.T) {
			N := n * _W
			hi := make(nat, n)

			t.Run("Zero", func(t *testing.T) {
				x := rndFermat(n)
				got := make(nat, n+1)
				fermatShiftBuf(got, x, 0, n, hi)
				if !fermatEqual(got, x, n) {
					t.Fatalf("shift by 0 ≠ identity\ngot  %v\nwant %v", got, x)
				}
			})

			t.Run("FullWidth", func(t *testing.T) {
				x := rndFermat(n)
				got := make(nat, n+1)
				fermatShiftBuf(got, x, N, n, hi)
				want := testRefFermatShift(x, N, n)
				if !fermatEqual(got, want, n) {
					t.Fatalf("shift by N mismatch\ngot  %v\nwant %v", got, want)
				}
			})

			t.Run("DoubleWidth", func(t *testing.T) {
				x := rndFermat(n)
				got := make(nat, n+1)
				fermatShiftBuf(got, x, 2*N, n, hi)
				if !fermatEqual(got, x, n) {
					t.Fatalf("shift by 2N ≠ identity\ngot  %v\nwant %v", got, x)
				}
			})

			t.Run("Random", func(t *testing.T) {
				for i := range 100 {
					a := rndFermat(n)
					s := (i * 17) % (2 * N)
					got := make(nat, n+1)
					fermatShiftBuf(got, a, s, n, hi)
					want := testRefFermatShift(a, s, n)
					if !fermatEqual(got, want, n) {
						t.Fatalf("fermatShiftBuf s=%d mismatch\na=%v\ngot  %v\nwant %v", s, a, got, want)
					}
				}
			})

			t.Run("WordAligned", func(t *testing.T) {
				for _, words := range []int{1, 2, n / 2, n, n + 1, 2*n - 1} {
					if words <= 0 || words > 2*n {
						continue
					}
					a := rndFermat(n)
					s := words * _W
					got := make(nat, n+1)
					fermatShiftBuf(got, a, s, n, hi)
					want := testRefFermatShift(a, s, n)
					if !fermatEqual(got, want, n) {
						t.Fatalf("word-aligned shift s=%d mismatch", s)
					}
				}
			})
		})
	}
}

func TestNTTConvolution(t *testing.T) {
	for _, k := range []int{2, 3, 4} {
		t.Run(fmt.Sprintf("k=%d", k), func(t *testing.T) {
			K := 1 << k
			n := 4

			a := make([]nat, K)
			b := make([]nat, K)
			for i := range K {
				a[i] = rndFermat(n)
				b[i] = rndFermat(n)
			}

			// Forward NTT of both
			np1 := n + 1
			aCopy := make(nat, K*np1)
			bCopy := make(nat, K*np1)
			for i := range K {
				copy(aCopy[i*np1:(i+1)*np1], a[i])
				copy(bCopy[i*np1:(i+1)*np1], b[i])
			}
			ntt(aCopy, K, np1, k, false)
			ntt(bCopy, K, np1, k, false)

			// Pointwise multiply mod (2^(n·_W)+1) using big.Int
			mod := testFermatMod(n)
			prod := make(nat, K*np1)
			for i := range K {
				ai := &Int{abs: nat(nil).set(aCopy[i*np1 : i*np1+n+1])}
				bi := &Int{abs: nat(nil).set(bCopy[i*np1 : i*np1+n+1])}
				pi := new(Int).Mul(ai, bi)
				pi.Mod(pi, mod)
				copy(prod[i*np1:(i+1)*np1], pi.abs)
			}

			// Inverse NTT of product
			ntt(prod, K, np1, k, true)

			// Divide by K
			tmp := make(nat, n+1)
			hi := make(nat, n)
			for i := range K {
				p := prod[i*np1 : (i+1)*np1]
				fermatShiftBuf(tmp, p, 2*n*_W-k, n, hi)
				copy(p, tmp)
				fermatNormalize(p, n)
			}

			// Compute reference convolution directly
			ref := make([]nat, K)
			for i := range K {
				ref[i] = make(nat, n+1)
				acc := make(nat, n+1)
				for j := range K {
					// ref[i] += a[j] * b[(i-j) mod K]
					idx := ((i-j)%K + K) % K
					aj := &Int{abs: nat(nil).set(a[j][:n+1])}
					bk := &Int{abs: nat(nil).set(b[idx][:n+1])}
					term := new(Int).Mul(aj, bk)
					term.Mod(term, mod)
					accI := &Int{abs: nat(nil).set(acc)}
					accI.Add(accI, term)
					accI.Mod(accI, mod)
					acc = make(nat, n+1)
					copy(acc, accI.abs)
				}
				copy(ref[i], acc)
			}

			for i := range K {
				if !fermatEqual(prod[i*np1:(i+1)*np1], ref[i], n) {
					t.Fatalf("convolution mismatch at index %d\ngot  %v\nwant %v", i, prod[i*np1:(i+1)*np1], ref[i])
				}
			}
		})
	}
}

func TestFFTMul(t *testing.T) {
	t.Run("SmallReference", func(t *testing.T) {
		// Compare against grade-school multiplication for absolute ground truth.
		for _, size := range []int{10, 50, 100, 200} {
			t.Run(fmt.Sprintf("%d", size), func(t *testing.T) {
				x := rndNat(size)
				y := rndNat(size)
				got := fftMul(nil, x, y)
				want := testMul(x, y)
				if got.cmp(want) != 0 {
					t.Fatalf("fftMul mismatch vs grade-school at size %d", size)
				}
			})
		}
	})

	t.Run("VsKaratsuba", func(t *testing.T) {
		// Compare against existing Karatsuba multiplication.
		for _, size := range []int{500, 1000, 2500, 5000, 10000} {
			if isRaceBuilder && size > 1e3 {
				continue
			}
			t.Run(fmt.Sprintf("%d", size), func(t *testing.T) {
				x := rndNat(size)
				y := rndNat(size)
				got := fftMul(nil, x, y)
				want := nat(nil).mul(nil, x, y)
				if got.cmp(want) != 0 {
					t.Fatalf("fftMul mismatch vs Karatsuba at size %d", size)
				}
			})
		}
	})

	t.Run("Large", func(t *testing.T) {
		if testing.Short() {
			t.Skip("skipping large FFT test in short mode")
		}
		for _, size := range []int{50000, 100000} {
			t.Run(fmt.Sprintf("%d", size), func(t *testing.T) {
				x := rndNat(size)
				y := rndNat(size)
				got := fftMul(nil, x, y)
				want := nat(nil).mul(nil, x, y)
				if got.cmp(want) != 0 {
					t.Fatalf("fftMul mismatch at size %d", size)
				}
			})
		}
	})
}

func TestFFTMulEdgeCases(t *testing.T) {
	t.Run("OneWordOperand", func(t *testing.T) {
		x := rndNat(5000)
		y := nat{42}
		got := fftMul(nil, x, y)
		want := nat(nil).mul(nil, x, y)
		if got.cmp(want) != 0 {
			t.Fatal("mismatch with 1-word operand")
		}
	})

	t.Run("EqualLength", func(t *testing.T) {
		n := 3000
		x := rndNat(n)
		y := rndNat(n)
		got := fftMul(nil, x, y)
		want := nat(nil).mul(nil, x, y)
		if got.cmp(want) != 0 {
			t.Fatal("mismatch with equal-length operands")
		}
	})

	t.Run("PowerOfTwo", func(t *testing.T) {
		for _, n := range []int{1024, 2048, 4096} {
			x := rndNat(n)
			y := rndNat(n)
			got := fftMul(nil, x, y)
			want := nat(nil).mul(nil, x, y)
			if got.cmp(want) != 0 {
				t.Fatalf("mismatch at power-of-two size %d", n)
			}
		}
	})

	t.Run("AllOnes", func(t *testing.T) {
		n := 3000
		x := make(nat, n)
		y := make(nat, n)
		for i := range x {
			x[i] = _M
			y[i] = _M
		}
		got := fftMul(nil, x, y)
		want := nat(nil).mul(nil, x, y)
		if got.cmp(want) != 0 {
			t.Fatal("mismatch with all-ones operands")
		}
	})

	t.Run("Unbalanced", func(t *testing.T) {
		x := rndNat(10000)
		y := rndNat(100)
		got := fftMul(nil, x, y)
		want := nat(nil).mul(nil, x, y)
		if got.cmp(want) != 0 {
			t.Fatal("mismatch with unbalanced operands")
		}
	})

	t.Run("ThresholdBoundary", func(t *testing.T) {
		for _, delta := range []int{-1, 0, 1} {
			n := fftThreshold + delta
			if n < 2 {
				continue
			}
			x := rndNat(n)
			y := rndNat(n)
			got := fftMul(nil, x, y)
			want := nat(nil).mul(nil, x, y)
			if got.cmp(want) != 0 {
				t.Fatalf("mismatch at threshold%+d (n=%d)", delta, n)
			}
		}
	})
}

func TestFFTSquare(t *testing.T) {
	// Squaring via FFT should match mul(x, x).
	for _, size := range []int{100, 1000, 3000, 5000} {
		t.Run(fmt.Sprintf("%d", size), func(t *testing.T) {
			x := rndNat(size)
			got := fftMul(nil, x, x)
			want := nat(nil).mul(nil, x, x)
			if got.cmp(want) != 0 {
				t.Fatalf("fftMul(x,x) mismatch at size %d", size)
			}
		})
	}
}

func TestFFTSqr(t *testing.T) {
	for _, size := range []int{100, 500, 1000, 3000, 5000} {
		t.Run(fmt.Sprintf("%d", size), func(t *testing.T) {
			x := rndNat(size)
			got := fftSqr(nil, x)
			want := testMul(x, x)
			if got.cmp(want) != 0 {
				t.Fatalf("fftSqr mismatch at size %d", size)
			}
		})
	}

	t.Run("AllOnes", func(t *testing.T) {
		x := make(nat, 3000)
		for i := range x {
			x[i] = _M
		}
		got := fftSqr(nil, x)
		want := testMul(x, x)
		if got.cmp(want) != 0 {
			t.Fatal("fftSqr all-ones mismatch")
		}
	})

	t.Run("VsMul", func(t *testing.T) {
		for _, size := range []int{3000, 5000, 10000} {
			if isRaceBuilder && size > 5e3 {
				continue
			}
			t.Run(fmt.Sprintf("%d", size), func(t *testing.T) {
				x := rndNat(size)
				got := fftSqr(nil, x)
				want := fftMul(nil, x, x)
				if got.cmp(want) != 0 {
					t.Fatalf("fftSqr vs fftMul mismatch at size %d", size)
				}
			})
		}
	})
}

func TestFFTSqrDispatch(t *testing.T) {
	setDuringTest(t, &fftThreshold, 100)

	for _, size := range []int{100, 500, 1000} {
		t.Run(fmt.Sprintf("%d", size), func(t *testing.T) {
			x := rndNat(size)
			got := nat(nil).sqr(nil, x)
			want := testMul(x, x)
			if got.cmp(want) != 0 {
				t.Fatalf("sqr dispatch mismatch at size %d", size)
			}
		})
	}
}

func TestFFTMulDispatch(t *testing.T) {
	setDuringTest(t, &fftThreshold, 100)

	for _, size := range []int{100, 500, 1000} {
		t.Run(fmt.Sprintf("%d", size), func(t *testing.T) {
			x := rndNat(size)
			y := rndNat(size)
			got := nat(nil).mul(nil, x, y)
			want := testMul(x, y)
			if got.cmp(want) != 0 {
				t.Fatalf("dispatch mismatch at size %d", size)
			}
		})
	}
}

func TestFftK(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping large fftK test in short mode")
	}
	for _, tc := range []struct {
		n    int
		want int
	}{
		{3999, 6},
		{4000, 7},
		{8000, 8},
		{16000, 9},
		{32000, 10},
		{64000, 11},
		{256000, 12},
		{1024000, 13},
	} {
		if got := fftK(tc.n); got != tc.want {
			t.Errorf("fftK(%d) = %d, want %d", tc.n, got, tc.want)
		}
	}
	// End-to-end: multiply at sizes that exercise k=12 and k=13.
	for _, n := range []int{600000, 1100000} {
		t.Run(fmt.Sprintf("mul/%d", n), func(t *testing.T) {
			x := rndNat(n)
			y := rndNat(n)
			got := fftMul(nil, x, y)
			want := nat(nil).mul(nil, x, y)
			if got.cmp(want) != 0 {
				t.Fatalf("fftMul mismatch at size %d", n)
			}
		})
	}
}

func testRefFermatNormalize(x nat, n int) nat {
	mod := testFermatMod(n)
	xi := new(Int).SetBits(append([]Word(nil), x[:n+1]...))
	xi.Mod(xi, mod)
	z := make(nat, n+1)
	copy(z, xi.abs)
	return z
}

func TestFermatNormalize(t *testing.T) {
	for _, n := range []int{1, 2, 4} {
		t.Run(fmt.Sprintf("n=%d", n), func(t *testing.T) {
			check := func(t *testing.T, label string, z nat) {
				t.Helper()
				orig := make(nat, n+1)
				copy(orig, z)
				want := testRefFermatNormalize(orig, n)
				fermatNormalize(z, n)
				if z[n] > 1 {
					t.Fatalf("%s: z[n]=%d after normalize", label, z[n])
				}
				if !fermatEqual(z, want, n) {
					t.Fatalf("%s:\ngot  %v\nwant %v", label, z, want)
				}
			}

			t.Run("HighWordGT1", func(t *testing.T) {
				z := make(nat, n+1)
				z[n] = 3
				check(t, "z[n]=3", z)
			})

			t.Run("HighWord1NonzeroLow", func(t *testing.T) {
				z := make(nat, n+1)
				z[0] = 5
				z[n] = 1
				check(t, "z[n]=1,z[0]=5", z)
			})

			t.Run("HighWord1ZeroLow", func(t *testing.T) {
				z := make(nat, n+1)
				z[n] = 1
				check(t, "z[n]=1,z[:n]=0", z)
			})

			t.Run("HighWordGT1SubBorrow", func(t *testing.T) {
				z := make(nat, n+1)
				z[n] = 2
				check(t, "z[n]=2", z)
			})

			t.Run("Random", func(t *testing.T) {
				for i := range 100 {
					z := rndFermat(n)
					z[n] = Word(i%4 + 1)
					check(t, fmt.Sprintf("rnd[%d]", i), z)
				}
			})
		})
	}
}

func testRefFermatDivK(x nat, k uint, n int) nat {
	mod := testFermatMod(n)
	xi := &Int{abs: nat(nil).set(x[:n+1])}
	pow := new(Int).Lsh(NewInt(1), k)
	inv := new(Int).ModInverse(pow, mod)
	r := new(Int).Mul(xi, inv)
	r.Mod(r, mod)
	z := make(nat, n+1)
	copy(z, r.abs)
	return z
}

func TestFermatDivK(t *testing.T) {
	for _, n := range []int{2, 4, 8} {
		t.Run(fmt.Sprintf("n=%d", n), func(t *testing.T) {
			t.Run("HighBitSet", func(t *testing.T) {
				x := make(nat, n+1)
				x[n] = 1
				x[0] = 7
				var k uint = 3
				z := make(nat, n+1)
				fermatDivK(z, x, k, n)
				want := testRefFermatDivK(x, k, n)
				if !fermatEqual(z, want, n) {
					t.Fatalf("highbit:\ngot  %v\nwant %v", z, want)
				}
			})

			t.Run("SubBorrow", func(t *testing.T) {
				x := make(nat, n+1)
				x[0] = 7
				var k uint = 3
				z := make(nat, n+1)
				fermatDivK(z, x, k, n)
				want := testRefFermatDivK(x, k, n)
				if !fermatEqual(z, want, n) {
					t.Fatalf("subborrow:\ngot  %v\nwant %v", z, want)
				}
			})

			t.Run("Random", func(t *testing.T) {
				for range 50 {
					x := rndFermat(n)
					var k uint = 3
					z := make(nat, n+1)
					fermatDivK(z, x, k, n)
					want := testRefFermatDivK(x, k, n)
					if !fermatEqual(z, want, n) {
						t.Fatalf("random:\ngot  %v\nwant %v", z, want)
					}
				}
			})
		})
	}
}

func TestFermatAddCarry(t *testing.T) {
	for _, n := range []int{1, 2, 4} {
		t.Run(fmt.Sprintf("n=%d", n), func(t *testing.T) {
			// x[:n]=1, y[:n]=max, x[n]=1. addVV wraps to 0
			// with carry 1. c = 1+1+0 = 2. subVW(0, 2) borrows.
			x := make(nat, n+1)
			x[0] = 1
			x[n] = 1
			y := make(nat, n+1)
			for i := range n {
				y[i] = _M
			}
			got := make(nat, n+1)
			fermatAdd(got, x, y, n)
			want := testRefFermatAdd(x, y, n)
			if !fermatEqual(got, want, n) {
				t.Fatalf("carry borrow:\ngot  %v\nwant %v", got, want)
			}
		})
	}
}

func TestFermatSubPosCarry(t *testing.T) {
	for _, n := range []int{1, 2, 4} {
		t.Run(fmt.Sprintf("n=%d", n), func(t *testing.T) {
			// pos >= neg, d != 0, subVW borrows → line 274-275.
			// x[n]=1, y small, x[:n]=0. borrow=0 when y[:n]=0.
			// subVV(0, 0)=0, borrow=0. pos=1, neg=0, d=1.
			// subVW(0, 1) borrows.
			x := make(nat, n+1)
			x[n] = 1
			y := make(nat, n+1)

			got := make(nat, n+1)
			fermatSub(got, x, y, n)
			want := testRefFermatSub(x, y, n)
			if !fermatEqual(got, want, n) {
				t.Fatalf("pos carry d=1: got %v want %v", got, want)
			}

			// x[n]=1, y[:n]=[1,0,...], borrow=0.
			// subVV(0,1) borrows → z[:n]=[max,max,...], borrow=1.
			// pos=1, neg=0+1=1, pos>=neg, d=0. No subVW.
			// Try: x[n]=1,x[0]=1, y=[2]. subVV(1,2) borrows.
			// z[:n]=[max,...], borrow=1. pos=1, neg=1, d=0.
			// Need d>0: x[n]=1,x[:n]=0, y[:n]=0 gives d=1. ✓ above.
		})
	}
}

func TestFermatShiftHighBit(t *testing.T) {
	for _, n := range []int{2, 4} {
		t.Run(fmt.Sprintf("n=%d", n), func(t *testing.T) {
			N := n * _W
			hi := make(nat, n)

			// x[n]=1 with word-aligned shift → line 332-333.
			x := make(nat, n+1)
			x[n] = 1
			got := make(nat, n+1)
			s := _W // word-aligned, m=1, r=0
			fermatShiftBuf(got, x, s, n, hi)
			want := testRefFermatShift(x, s, n)
			if !fermatEqual(got, want, n) {
				t.Fatalf("x[n]=1 aligned: got %v want %v", got, want)
			}

			// x[n]=1 with non-word-aligned shift → line 334-335.
			s2 := _W + 3 // m=1, r=3
			fermatShiftBuf(got, x, s2, n, hi)
			want = testRefFermatShift(x, s2, n)
			if !fermatEqual(got, want, n) {
				t.Fatalf("x[n]=1 unaligned: got %v want %v", got, want)
			}

			// Also test negative half (s >= N).
			s3 := N + _W
			fermatShiftBuf(got, x, s3, n, hi)
			want = testRefFermatShift(x, s3, n)
			if !fermatEqual(got, want, n) {
				t.Fatalf("x[n]=1 neg half: got %v want %v", got, want)
			}
		})
	}
}

func TestFermatPointwiseSqrHighBit(t *testing.T) {
	for _, n := range []int{2, 4} {
		t.Run(fmt.Sprintf("n=%d", n), func(t *testing.T) {
			// a[n]=1 → a = 2^N ≡ -1. (-1)^2 = 1.
			a := make(nat, n+1)
			a[n] = 1
			stk := getStack()
			tp := make(nat, 2*n)
			fermatPointwiseSqr(stk, a, n, tp)
			stk.free()
			want := make(nat, n+1)
			want[0] = 1
			if !fermatEqual(a, want, n) {
				t.Fatalf("(-1)^2: got %v want %v", a, want)
			}

			// a[n]=1, a[0]=1 → a = 2^N+1 ≡ 0. 0^2 = 0.
			a2 := make(nat, n+1)
			a2[0] = 1
			a2[n] = 1
			tp2 := make(nat, 2*n)
			stk2 := getStack()
			fermatPointwiseSqr(stk2, a2, n, tp2)
			stk2.free()
			zero := make(nat, n+1)
			if !fermatEqual(a2, zero, n) {
				t.Fatalf("0^2: got %v", a2)
			}

			// Random a with a[n]=1 set after randomization.
			a3 := rndFermat(n)
			orig := make(nat, n+1)
			copy(orig, a3)
			a3[n] = 1
			origHigh := make(nat, n+1)
			copy(origHigh, a3)
			tp3 := make(nat, 2*n)
			stk3 := getStack()
			fermatPointwiseSqr(stk3, a3, n, tp3)
			stk3.free()
			// Reference: compute via big.Int.
			mod := testFermatMod(n)
			xi := &Int{abs: nat(nil).set(origHigh[:n+1])}
			ref := new(Int).Mul(xi, xi)
			ref.Mod(ref, mod)
			wantN := make(nat, n+1)
			copy(wantN, ref.abs)
			if !fermatEqual(a3, wantN, n) {
				t.Fatalf("random sqr: got %v want %v", a3, wantN)
			}
		})
	}
}

func testRefFermatMul(a, b nat, n int) nat {
	mod := testFermatMod(n)
	ai := &Int{abs: nat(nil).set(a[:n+1])}
	bi := &Int{abs: nat(nil).set(b[:n+1])}
	r := new(Int).Mul(ai, bi)
	r.Mod(r, mod)
	z := make(nat, n+1)
	copy(z, r.abs)
	return z
}

func TestFermatPointwiseMulHighBit(t *testing.T) {
	for _, n := range []int{2, 4} {
		t.Run(fmt.Sprintf("n=%d", n), func(t *testing.T) {
			t.Run("AHigh", func(t *testing.T) {
				a := make(nat, n+1)
				a[n] = 1
				b := rndFermat(n)
				want := testRefFermatMul(a, b, n)
				stk := getStack()
				tp := make(nat, 2*n)
				fermatPointwiseMul(stk, a, b, n, tp)
				stk.free()
				if !fermatEqual(a, want, n) {
					t.Fatalf("a=-1:\ngot  %v\nwant %v", a, want)
				}
			})

			t.Run("BHigh", func(t *testing.T) {
				a := rndFermat(n)
				b := make(nat, n+1)
				b[n] = 1
				want := testRefFermatMul(a, b, n)
				stk := getStack()
				tp := make(nat, 2*n)
				fermatPointwiseMul(stk, a, b, n, tp)
				stk.free()
				if !fermatEqual(a, want, n) {
					t.Fatalf("b=-1:\ngot  %v\nwant %v", a, want)
				}
			})

			t.Run("BothHigh", func(t *testing.T) {
				a := make(nat, n+1)
				a[n] = 1
				b := make(nat, n+1)
				b[n] = 1
				want := testRefFermatMul(a, b, n)
				stk := getStack()
				tp := make(nat, 2*n)
				fermatPointwiseMul(stk, a, b, n, tp)
				stk.free()
				if !fermatEqual(a, want, n) {
					t.Fatalf("(-1)*(-1):\ngot  %v\nwant %v", a, want)
				}
			})

			t.Run("BothHighNonzeroLow", func(t *testing.T) {
				a := rndFermat(n)
				a[n] = 1
				b := rndFermat(n)
				b[n] = 1
				want := testRefFermatMul(a, b, n)
				stk := getStack()
				tp := make(nat, 2*n)
				fermatPointwiseMul(stk, a, b, n, tp)
				stk.free()
				if !fermatEqual(a, want, n) {
					t.Fatalf("both high+low:\ngot  %v\nwant %v", a, want)
				}
			})
		})
	}
}

// TODO(nealpatel): Remove?
func BenchmarkFFTMul(b *testing.B) {
	sizes := []int{10000, 100000, 1000000}
	for _, n := range sizes {
		if isRaceBuilder && n > 1e4 {
			continue
		}
		b.Run(fmt.Sprintf("%d", n), func(b *testing.B) {
			x := rndNat(n)
			y := rndNat(n)
			var z nat
			b.ResetTimer()
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				z = fftMul(z, x, y)
			}
		})
	}
}
