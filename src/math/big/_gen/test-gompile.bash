#!/usr/bin/env bash
# Copyright 2026 The Go Authors. All rights reserved.
# Use of this source code is governed by a BSD-style
# license that can be found in the LICENSE file.

# Usage: test-gompile.bash {sim|hardware}
# Requires the tree's built Go toolchain and installed gompile-verified
# (src/cmd/gompile/mkbackend.bash). sim builds cudasim with ${HOSTCC:-gcc};
# hardware needs a CUDA driver and a visible GPU that can JIT sm_86 PTX.

set -euo pipefail

if [[ $# != 1 || ( $1 != sim && $1 != hardware ) ]]; then
	echo 'usage: test-gompile.bash {sim|hardware}' >&2
	exit 2
fi

GOROOT=$(cd -- "$(dirname -- "$0")/../../../.." && pwd)
export GOROOT
go="$GOROOT/bin/go"
if [[ ! -x $go ]]; then
	echo "missing Go toolchain: $go (run src/make.bash)" >&2
	exit 1
fi
export CC=/bin/false CGO_ENABLED=bindings GOEXPERIMENT=runtimecgopurego,cgobindings GOTOOLCHAIN=local
# Use the same worker and entry name for both images to exercise the module cache.
export GGC_REQUIRE_CUDA=1 GGC_CUDA_WARM=1 GGC_TEST_GOMPILE=1
unset GGC_CUDA_MUL_BLOCK GGC_CUDA_MOD_BLOCK GGC_CUDA_EXP_KERNEL

if [[ $1 == sim ]]; then
	echo '--- gompile acceptance: simulated CUDA driver (not a GPU)'
	dir=$(mktemp -d)
	trap 'rm -rf "$dir"' EXIT
	"$GOROOT/src/math/big/_gen/cudasim/build.bash" "$dir"
	export GGC_CUDA_SIMULATOR=1 LD_LIBRARY_PATH="$dir${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
else
	echo '--- gompile acceptance: hardware CUDA driver'
	unset GGC_CUDA_SIMULATOR
fi

out=$("$go" test -count=1 -tags cuda -v -timeout 2m -run '^TestGompileTranspose$' math/big 2>&1) || {
	printf '%s\n' "$out" >&2
	exit 1
}
printf '%s\n' "$out"
grep -q '^--- PASS: TestGompileTranspose (' <<<"$out" || {
	echo 'TestGompileTranspose did not run and pass' >&2
	exit 1
}
