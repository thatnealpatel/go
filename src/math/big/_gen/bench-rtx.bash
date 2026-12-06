#!/usr/bin/env bash
# Copyright 2026 The Go Authors. All rights reserved.
# Use of this source code is governed by a BSD-style
# license that can be found in the LICENSE file.

# Paired benchmarks of the cuda-tagged device routes against the CPU, on
# a machine that passes _gen/test-rtx.bash. Usage:
#
#	bench-rtx.bash [outdir]
#
# The environment is held fixed and only -tags cuda and the session
# lifetime change between runs:
#
#	cpu.txt            no tag: the CPU paths
#	cuda-cold.txt      -tags cuda, a session (context, modules, buffers) per call or batch
#	cuda-warm.txt      -tags cuda, one session held by the test binary
#	cuda-devcarry.txt  BenchmarkIntMul only, warm, carries resolved by the Carry kernel
#	add-*.txt          BenchmarkIntAdd256, the four-word integration control
#
# ns/op is host to host: packing, transfers, synchronization and results
# included. In the cuda runs, kernel-ns/op (launch through synchronize),
# copy-ns/op (transfers) and pack-ns/op (host packing and carries) are
# parts of ns/op. A line of a device route without kernel-ns/op ran on the
# CPU: that item or size was not eligible, or the device failed.
# selected of BenchmarkMulPairsBatch keeps inner products on the device;
# hostrounds returns them to the host.
#
# BENCH selects benchmarks and COUNT the repetitions. BENCH is a go test
# -bench pattern: one regexp per name element, separated by slashes, as in
#
#	BENCH='^BenchmarkExpBatch$/^mod=same$/^e=full$/^bits=2048$/^jobs=(1|16|256)$'
#
# The default selection takes hours; its serial cases at 65536 jobs
# dominate.

set -euo pipefail

GOROOT=$(cd -- "$(dirname -- "$0")/../../../.." && pwd)
export GOROOT
go="$GOROOT/bin/go"
export CC=/bin/false CGO_ENABLED=bindings GOEXPERIMENT=runtimecgopurego,cgobindings GOTOOLCHAIN=local
unset GGC_CUDA_SIMULATOR GGC_CUDA_WARM GGC_CUDA_ROUTES GGC_CUDA_ADD GGC_CUDA_MUL_CARRY GGC_REQUIRE_CUDA

out=${1:-$(mktemp -d)}
mkdir -p "$out"
bench=${BENCH:-'^(BenchmarkIntMul|BenchmarkMulBatch|BenchmarkMulPairsBatch|BenchmarkExpBatch|BenchmarkProbablyPrimeBatch|BenchmarkModInverseBatch)$'}
count=${COUNT:-5}

# Device 0 must be a GPU, not absent and not the simulator.
GGC_REQUIRE_CUDA=1 "$go" test -count=1 -tags cuda -v -run '^TestCUDADevice$' math/big || {
	echo 'CUDA device check failed: run _gen/test-rtx.bash first' >&2
	exit 1
}

run() {
	local file=$1 sel=$2
	shift 2
	echo "--- $file"
	"$go" test "$@" -run '^$' -bench "$sel" -benchmem -count="$count" -timeout 0 math/big | tee "$out/$file"
}

# The four-word nat.add route stays off outside its own benchmark: at 256
# bits the CPU stages of the other routes would otherwise make a device
# call for every four-word addition.
run cpu.txt "$bench"
GGC_CUDA_ADD=0 run cuda-cold.txt "$bench" -tags cuda
GGC_CUDA_ADD=0 GGC_CUDA_WARM=1 run cuda-warm.txt "$bench" -tags cuda
GGC_CUDA_ADD=0 GGC_CUDA_WARM=1 GGC_CUDA_MUL_CARRY=device run cuda-devcarry.txt '^BenchmarkIntMul$' -tags cuda

run add-cpu.txt '^BenchmarkIntAdd256$'
run add-cuda-cold.txt '^BenchmarkIntAdd256$' -tags cuda
GGC_CUDA_WARM=1 run add-cuda-warm.txt '^BenchmarkIntAdd256$' -tags cuda

for f in cuda-cold.txt cuda-warm.txt cuda-devcarry.txt; do
	if ! grep -q 'kernel-ns/op' "$out/$f"; then
		echo "$f: no benchmark reported kernel-ns/op: nothing ran on the device" >&2
		exit 1
	fi
done
echo "Results are in $out. Compare with: benchstat $out/cpu.txt $out/cuda-cold.txt $out/cuda-warm.txt"
