#!/usr/bin/env bash
# Copyright 2026 The Go Authors. All rights reserved.
# Use of this source code is governed by a BSD-style
# license that can be found in the LICENSE file.

# Opt-in hardware acceptance for the bigcuda Int.Add fast path, not a
# correctness fallback test. It requires a CUDA driver with device 0 visible
# and uses the bin/go of the GOROOT containing this script.

set -euo pipefail

GOROOT=$(cd -- "$(dirname -- "$0")/../../../.." && pwd)
export GOROOT
go="$GOROOT/bin/go"
export CC=/bin/false CGO_ENABLED=bindings GOEXPERIMENT=runtimecgopurego,cgobindings GOTOOLCHAIN=local GGC_REQUIRE_CUDA=1

# Don't silently succeed on a tree or configuration without the backend.
list=$("$go" test -tags bigcuda -list '^TestCUDA' math/big)
for t in TestCUDADeviceAdd TestCUDAIntAdd TestCUDAExistingContext; do
	printf '%s\n' "$list" | grep -qx "$t" || { echo "missing hardware test: $t" >&2; exit 1; }
done
"$go" test -count=1 -tags bigcuda -v -run '^TestCUDA(DeviceAdd|ExistingContext)$' math/big

# Int.Add intentionally falls back on driver errors. Check the success-only
# copy was actually reached from the public API, not just from a direct launch.
profile=$(mktemp)
trap 'rm -f "$profile"' EXIT
"$go" test -count=1 -tags bigcuda -v -run '^TestCUDAIntAdd$' -coverprofile="$profile" math/big
line=$(awk '/^[[:space:]]*copy\(z, sum\[:\]\)/ { print NR }' "$GOROOT/src/math/big/nat_cuda_linux_amd64.go")
[ -n "$line" ] && [ "$(printf '%s\n' "$line" | wc -l)" = 1 ] || { echo 'cannot identify CUDA success branch' >&2; exit 1; }
awk -v line="$line" '/^math\/big\/nat_cuda_linux_amd64\.go:/ {
	sub(/^[^:]+:/, "", $1); split($1, pos, /[.,]/)
	if (pos[1]+0 <= line+0 && line+0 <= pos[3]+0 && $3 > 0) hit=1
} END {exit !hit}' "$profile" || {
	echo 'math/big.Int.Add never published a GPU result' >&2; exit 1
}
echo 'CUDA acceptance passed against the loaded driver, including native Int.Add dispatch.'
