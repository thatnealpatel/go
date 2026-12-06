// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

//go:build cuda && linux && !android && amd64 && goexperiment.cgobindings && goexperiment.runtimecgopurego && cgobindings

package big

func expBatch(z, x, y, m []*Int) []bool {
	var dev func([]Int, []int) bool
	if cudaBatchEnabled {
		dev = func(t []Int, idx []int) bool { return expBatchDevice(t, idx, x, y, m) }
	}
	return expBatchStaged(z, x, y, m, dev)
}

// expBatchDevice sets t[i] = x[i]**y[i] mod m[i] for the eligible items
// listed in idx (see expBatchEligible).
func expBatchDevice(t []Int, idx []int, x, y, m []*Int) bool {
	return false
}

func probablyPrimeBatch(x []*Int, n int) []bool {
	stage := millerRabinStageCPU
	if cudaBatchEnabled {
		stage = func(jobs []millerRabinJob) []bool {
			if pass, ok := millerRabinStageDevice(jobs); ok {
				return pass
			}
			return millerRabinStageCPU(jobs)
		}
	}
	return probablyPrimeBatchStages(x, n, stage)
}

// millerRabinStageDevice runs every (candidate, base) round on the device
// and reports per job whether all its rounds pass.
func millerRabinStageDevice(jobs []millerRabinJob) ([]bool, bool) {
	return nil, false
}

func modInverseBatch(z, g []*Int, n *Int) []bool {
	modMul := modMulBatchCPU
	if cudaBatchEnabled {
		modMul = func(a, b []nat, m nat) []nat {
			if d, ok := modMulBatchDevice(a, b, m); ok {
				return d
			}
			return modMulBatchCPU(a, b, m)
		}
	}
	return modInverseBatchTree(z, g, n, modMul)
}

// modMulBatchDevice returns d[i] = a[i]*b[i] mod m (one tree level).
func modMulBatchDevice(a, b []nat, m nat) ([]nat, bool) {
	return nil, false
}
