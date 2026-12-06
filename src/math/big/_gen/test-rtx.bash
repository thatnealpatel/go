#!/usr/bin/env bash
# Copyright 2026 The Go Authors. All rights reserved.
# Use of this source code is governed by a BSD-style
# license that can be found in the LICENSE file.

# Opt-in hardware acceptance for the cuda-tagged device routes, not a
# correctness fallback test. It requires a CUDA driver with device 0 visible
# and uses the bin/go of the GOROOT containing this script. It fails on the
# simulated driver of _gen/cudasim (see _gen/test-sim.bash).

set -euo pipefail

GOROOT=$(cd -- "$(dirname -- "$0")/../../../.." && pwd)
export GOROOT
go="$GOROOT/bin/go"
export CC=/bin/false CGO_ENABLED=bindings GOEXPERIMENT=runtimecgopurego,cgobindings GOTOOLCHAIN=local GGC_REQUIRE_CUDA=1
# TestCUDADevice fails on the simulator unless a run declares it.
unset GGC_CUDA_SIMULATOR GGC_CUDA_WARM GGC_CUDA_ROUTES GGC_CUDA_ADD GGC_CUDA_MUL_CARRY
unset GGC_CUDA_MUL_BLOCK GGC_CUDA_MOD_BLOCK GGC_CUDA_EXP_KERNEL

# Tests that must run and pass, with cold and with warm sessions. A route
# that claims the GPU adds here the test requiring that its public or batch
# entry published device-computed results (requirePublished in the cuda
# tests): a numerically correct run can otherwise pass on CPU fallback.
required=(
	TestCUDADevice          # device 0 is a GPU, not the simulator
	TestCUDADeviceAdd
	TestCUDAExistingContext
	TestCUDASession
	TestCUDASessionReentry  # a route reached from inside a session falls back to the CPU
	TestCUDAIntAdd          # Int.Add published nat.add device sums
	TestCUDAIntMul          # Int.Mul/nat.mul published nat.mul device products (host and device carry)
	TestCUDAIntSqr          # Int.Mul(x, x)/nat.sqr published nat.sqr device squares
	TestCUDAMulEligibility  # nat.mul published exactly at the scalar route's size bounds
	TestCUDAMulBatch        # mulBatch published host-to-host device products, chunked and mixed
	TestCUDAMulPairsBatch   # mulPairsBatch published resident-pipeline products, inner products not downloaded
	TestCUDAExpBatch        # expBatch published montexp results for every eligible item (moduli up to 2048 bits)
	TestCUDAExpBatchAlias   # expBatch published device results into outputs that alias inputs
	TestCUDAExpBatchKernels # expBatch published results of montexp and of the montpow prototype
	TestCUDAProbablyPrimeBatch    # probablyPrimeBatch used millerrabin verdicts for every filter survivor
	TestCUDAMillerRabinStage      # millerrabin verdicts decided by the first base, a later base, or none
	TestCUDAModInverseBatch       # modInverseBatch published resident-tree inverses, with failure isolation
	TestCUDAModInverseBatchAlias  # modInverseBatch published device inverses into aliased outputs
)

# Don't silently succeed on a tree or configuration without the backend.
list=$("$go" test -tags cuda -list '^TestCUDA' math/big)
for t in "${required[@]}"; do
	printf '%s\n' "$list" | grep -qx "$t" || { echo "missing hardware test: $t" >&2; exit 1; }
done

# Check the device first, so a missing or simulated driver is named as such.
"$go" test -count=1 -tags cuda -v -run '^TestCUDADevice$' math/big || {
	echo 'CUDA device check failed: no usable driver, or a simulated driver that is not hardware' >&2
	exit 1
}

# Cold runs create a context for every call or batch, so they take a
# while: print each test as it runs.
run=$(IFS='|'; echo "${required[*]}")
log=$(mktemp)
trap 'rm -f "$log"' EXIT
for warm in 0 1; do
	echo "--- GGC_CUDA_WARM=$warm"
	GGC_CUDA_WARM=$warm "$go" test -count=1 -tags cuda -v -timeout 60m -run "^($run)\$" math/big 2>&1 | tee "$log" || {
		echo "CUDA acceptance failed (GGC_CUDA_WARM=$warm)" >&2
		exit 1
	}
	for t in "${required[@]}"; do
		grep -q "^--- PASS: $t (" "$log" || { echo "$t did not pass (GGC_CUDA_WARM=$warm)" >&2; exit 1; }
	done
done

# NVIDIA's assembler is optional: the driver has already compiled each PTX
# file that a required test loaded.
if command -v ptxas >/dev/null; then
	for ptx in "$GOROOT"/src/math/big/*.ptx; do
		ptxas -arch=sm_86 "$ptx" -o /dev/null
	done
	echo 'ptxas assembled every PTX file for sm_86.'
else
	echo 'ptxas is not on PATH: the PTX files were not assembled offline.'
fi
echo 'CUDA acceptance passed against the loaded hardware driver, cold and warm: every required route published device results.'
