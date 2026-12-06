#!/usr/bin/env bash
# Copyright 2026 The Go Authors. All rights reserved.
# Use of this source code is governed by a BSD-style
# license that can be found in the LICENSE file.

# Opt-in, maintainer-only: runs the cuda-tagged math/big device paths end to
# end through the simulated driver in _gen/cudasim, which interprets the
# checked-in PTX on the CPU. It is NOT a GPU. A pass shows that the device
# plumbing, fallback and kernels behave under the simulator's PTX semantics,
# bounds and launch-contract checks; it says nothing about hardware, and its
# timings are not GPU timings. _gen/test-rtx.bash rejects this driver.
#
# The simulator is built with the host C compiler (${HOSTCC:-gcc}), which
# ordinary builds of the package never need. The device tests run with cold
# and warm sessions (GGC_CUDA_WARM) and in forward, reverse and shuffled
# thread orders (CUDASIM_ORDER), then the whole package runs once on the
# simulator. To run benchmarks on it by hand, build the simulator with
# _gen/cudasim/build.bash DIR and set the variables exported below.

set -euo pipefail

GOROOT=$(cd -- "$(dirname -- "$0")/../../../.." && pwd)
export GOROOT
go="$GOROOT/bin/go"

banner='*** SIMULATED CUDA DRIVER (cudasim): NOT A GPU, NOT HARDWARE ACCEPTANCE ***'
echo "$banner"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
"$GOROOT/src/math/big/_gen/cudasim/build.bash" "$dir"
echo 'cudasim unit checks passed'

export CC=/bin/false CGO_ENABLED=bindings GOEXPERIMENT=runtimecgopurego,cgobindings GOTOOLCHAIN=local
unset GGC_CUDA_ROUTES GGC_CUDA_ADD GGC_CUDA_MUL_CARRY GGC_CUDA_MUL_BLOCK GGC_CUDA_MOD_BLOCK GGC_CUDA_EXP_KERNEL
export GGC_REQUIRE_CUDA=1 GGC_CUDA_SIMULATOR=1 LD_LIBRARY_PATH="$dir${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

for warm in 0 1; do
	for order in forward reverse shuffle:1; do
		echo "--- simulated: GGC_CUDA_WARM=$warm CUDASIM_ORDER=$order"
		out=$(GGC_CUDA_WARM=$warm CUDASIM_ORDER=$order "$go" test -count=1 -tags cuda -v -run '^TestCUDA' math/big 2>&1) || {
			printf '%s\n' "$out"
			echo "simulated device tests failed (GGC_CUDA_WARM=$warm CUDASIM_ORDER=$order)" >&2
			exit 1
		}
		printf '%s\n' "$out" | grep -E '^(--- |ok|cudasim:)|published|CUDA device' || true
		# With GGC_REQUIRE_CUDA=1 and GGC_CUDA_SIMULATOR=1, no device test may skip.
		if printf '%s\n' "$out" | grep -q '^--- SKIP'; then
			echo 'a device test skipped on the simulator' >&2
			exit 1
		fi
	done
done

echo '--- simulated: whole package, cold sessions'
"$go" test -count=1 -tags cuda math/big
echo "$banner"
echo 'Simulated-driver run passed. This is not a GPU result.'
