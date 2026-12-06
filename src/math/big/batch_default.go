// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build !(cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings)

package big

// The batch entries; see batch.go for their shared semantics.

// mulBatch sets z[i] = x[i]*y[i] like z[i].Mul(x[i], y[i]).
func mulBatch(z, x, y []*Int) {
	mulBatchCPU(z, x, y)
}

// mulPairsBatch sets z[i] = (a[i]*b[i]) * (c[i]*d[i]).
func mulPairsBatch(z, a, b, c, d []*Int) {
	mulPairsBatchCPU(z, a, b, c, d)
}

// expBatch sets z[i] like z[i].Exp(x[i], y[i], m[i]);
// ok[i] is false, and z[i] unchanged, where Exp would return nil.
func expBatch(z, x, y, m []*Int) (ok []bool) {
	return expBatchCPU(z, x, y, m)
}

// probablyPrimeBatch reports x[i].ProbablyPrime(n) for each i.
func probablyPrimeBatch(x []*Int, n int) []bool {
	return probablyPrimeBatchCPU(x, n)
}

// modInverseBatch sets z[i] like z[i].ModInverse(g[i], n);
// ok[i] is false, and z[i] unchanged, where ModInverse would return nil.
func modInverseBatch(z, g []*Int, n *Int) (ok []bool) {
	return modInverseBatchCPU(z, g, n)
}
