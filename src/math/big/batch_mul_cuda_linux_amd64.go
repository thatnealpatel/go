// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

// cudaMulEnabled enables the scalar route of nat.mul and nat.sqr. No
// crossover has been measured, so it is off by default.
var cudaMulEnabled = false

// Bounds of the scalar route, in Words. cudaMulMinWords is a placeholder,
// not a measured crossover; cudaMulMaxWords bounds the product (and so the
// device workspace).
var (
	cudaMulMinWords = 1 << 10
	cudaMulMaxWords = 1 << 24
)

// mulDeviceEligible reports whether the scalar route takes an m-by-n-word product.
func mulDeviceEligible(m, n int) bool {
	return cudaMulEnabled && min(m, n) > 0 && max(m, n) >= cudaMulMinWords && m+n <= cudaMulMaxWords
}

// mul sets z = x*y, using stk for temporary storage.
// The caller may pass stk == nil to request that mul obtain and release one itself.
func (z nat) mul(stk *stack, x, y nat) nat {
	if mulDeviceEligible(len(x), len(y)) {
		if p, ok := z.mulDevice(x, y); ok {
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
			return p
		}
	}
	return z.sqrCPU(stk, x)
}

// mulDevice computes x*y (every limb, normalized) on the device. z may
// alias x or y: write z only after the device work has succeeded.
func (z nat) mulDevice(x, y nat) (nat, bool) {
	return z, false
}

func mulBatch(z, x, y []*Int) {
	checkBatch(len(z), x, y)
	var t []Int
	ok := false
	if cudaBatchEnabled {
		t, ok = mulBatchDevice(x, y)
	}
	if !ok {
		t = mulBatchStage(x, y)
	}
	commitBatch(z, t, nil)
}

// mulBatchDevice returns t[i] = x[i]*y[i] computed on the device.
func mulBatchDevice(x, y []*Int) ([]Int, bool) {
	return nil, false
}

func mulPairsBatch(z, a, b, c, d []*Int) {
	checkBatch(len(z), a, b, c, d)
	var t []Int
	ok := false
	if cudaBatchEnabled {
		t, ok = mulPairsBatchDevice(a, b, c, d)
	}
	if !ok {
		ab := mulBatchStage(a, b)
		cd := mulBatchStage(c, d)
		t = mulBatchStage(intPtrs(ab), intPtrs(cd))
	}
	commitBatch(z, t, nil)
}

// mulPairsBatchDevice returns t[i] = (a[i]*b[i]) * (c[i]*d[i]),
// keeping the inner products on the device.
func mulPairsBatchDevice(a, b, c, d []*Int) ([]Int, bool) {
	return nil, false
}
