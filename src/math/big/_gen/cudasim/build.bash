#!/usr/bin/env bash
# Copyright 2026 The Go Authors. All rights reserved.
# Use of this source code is governed by a BSD-style
# license that can be found in the LICENSE file.

# Usage: build.bash DIR
#
# Builds the simulated CUDA driver as DIR/libcuda.so.1 with the host C
# compiler (${HOSTCC:-gcc}; ordinary Go builds never need it), then runs its
# unit checks. Point LD_LIBRARY_PATH at DIR to load it instead of a real
# driver. It is not a GPU.

set -euo pipefail

[ $# = 1 ] || { echo 'usage: build.bash DIR' >&2; exit 2; }
src=$(cd -- "$(dirname -- "$0")" && pwd)
out=$1
mkdir -p "$out"
cc=${HOSTCC:-gcc}
flags=(-std=c11 -D_GNU_SOURCE -O2 -g -Wall -Wextra -Werror -fvisibility=hidden)

"$cc" "${flags[@]}" -fPIC -shared -Wl,-soname,libcuda.so.1 -o "$out/libcuda.so.1" \
	"$src/driver.c" "$src/ptx.c" -pthread
"$cc" "${flags[@]}" -o "$out/cudasim-check" "$src/check.c" -L"$out" -l:libcuda.so.1 \
	-Wl,-rpath,"$out" -pthread
"$out/cudasim-check" "$src/../../add256.ptx" 2>"$out/check.log" || {
	cat "$out/check.log" >&2
	exit 1
}
