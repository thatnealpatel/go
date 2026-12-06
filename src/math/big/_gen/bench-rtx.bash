#!/usr/bin/env bash
# Copyright 2026 The Go Authors. All rights reserved.
# Use of this source code is governed by a BSD-style
# license that can be found in the LICENSE file.

# Paired benchmarks of the cuda-tagged device routes against the CPU, on
# a machine that passes _gen/test-rtx.bash. Usage:
#
#	bench-rtx.bash [outdir]
#
# The benchmarks are ordinary ones of math/big, with the same names in
# both builds. This script only repeats, with the environment set below,
#
#	go test -run '^$' -bench "$BENCH" -benchmem -cpu=$CPU -count=$COUNT math/big
#
# changing nothing but -tags cuda and the session lifetime between runs:
#
#	cpu.txt            no tag: the CPU paths
#	cpu-workers.txt    no tag: the workers cases alone, with -cpu=$WORKERS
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
# CPU is the -cpu list (default 1) and COUNT the repetitions (default 7).
# The workers case of a batch benchmark runs the scalar API on GOMAXPROCS
# goroutines, so with -cpu=1 it repeats serial: cpu-workers.txt runs those
# cases with -cpu=$WORKERS (default: every CPU). To pin, run this script
# under taskset with at least that many CPUs in the mask; the mask then
# also holds the driver's threads in the cuda runs.
#
# BENCH selects benchmarks. It is a go test -bench pattern: one regexp per
# name element, separated by slashes, as in
#
#	BENCH='^BenchmarkExpBatch$/^mod=same$/^e=full$/^bits=2048$/^jobs=(1|16|256)$'
#
# With BENCH set, cpu-workers.txt is not written: put the wanted values
# in CPU. The default selection takes hours; its serial cases at 65536
# jobs dominate.

set -euo pipefail

GOROOT=$(cd -- "$(dirname -- "$0")/../../../.." && pwd)
export GOROOT
go="$GOROOT/bin/go"
export CC=/bin/false CGO_ENABLED=bindings GOEXPERIMENT=runtimecgopurego,cgobindings GOTOOLCHAIN=local
unset GGC_CUDA_SIMULATOR GGC_CUDA_WARM GGC_CUDA_ROUTES GGC_CUDA_ADD GGC_CUDA_MUL_CARRY GGC_REQUIRE_CUDA GGC_CUDA_EXP_KERNEL

out=${1:-$(mktemp -d)}
mkdir -p "$out"
bench=${BENCH:-'^(BenchmarkIntMul|BenchmarkMulBatch|BenchmarkMulPairsBatch|BenchmarkExpBatch|BenchmarkProbablyPrimeBatch|BenchmarkModInverseBatch)$'}
count=${COUNT:-7}
cpu=${CPU:-1}
workers=${WORKERS:-$(nproc)}

# Device 0 must be a GPU, not absent and not the simulator.
GGC_REQUIRE_CUDA=1 "$go" test -count=1 -tags cuda -v -run '^TestCUDADevice$' math/big || {
	echo 'CUDA device check failed: run _gen/test-rtx.bash first' >&2
	exit 1
}

run() {
	local file=$1 sel=$2
	shift 2
	echo "--- $file"
	"$go" test "$@" -run '^$' -bench "$sel" -benchmem -cpu="$cpu" -count="$count" -timeout 0 math/big | tee -a "$out/$file"
}

# The four-word nat.add route stays off outside its own benchmark: at 256
# bits the CPU stages of the other routes would otherwise make a device
# call for every four-word addition.
rm -f "$out"/*.txt
run cpu.txt "$bench"
if [ -z "${BENCH:-}" ]; then
	# The workers cases, by the depth of each benchmark's names.
	for sel in \
		'^BenchmarkMulBatch$/./.' \
		'^BenchmarkMulPairsBatch$/./.' \
		'^BenchmarkExpBatch$/./././.' \
		'^BenchmarkProbablyPrimeBatch$/./.' \
		'^BenchmarkModInverseBatch$/././.'; do
		cpu=$workers run cpu-workers.txt "$sel/^workers\$"
	done
fi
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
