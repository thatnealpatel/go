#!/usr/bin/env bash
# Copyright 2026 The Go Authors. All rights reserved.
# Use of this source code is governed by a BSD-style
# license that can be found in the LICENSE file.

# verify.bash checks the compiler, the Lean theorems, and the exact
# artifacts going into math/big, in the Go tree containing this script.
# It requires a built toolchain in $GOROOT/bin, Lake (see
# $GOROOT/lean-toolchain), and Python 3, and it installs the freshly
# built backend into GOTOOLDIR with src/cmd/gompile/mkbackend.bash.
# It is a maintainer check, not part of all.bash.
# Proofs/TensorLean/verify.py is the separate, heavier check.

set -euo pipefail

GOROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
export GOROOT GOTOOLCHAIN=local
go="$GOROOT/bin/go"
cd "$GOROOT"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake build
lake build Proofs.PtxProof.Amd64
python3 -B Proofs/test_checkptx.py
python3 -B Proofs/test_compile.py

# A successful Lean build alone would also accept sorry. Audit the
# dependencies of the compiler, arithmetic, and realizability theorems.
lake env lean --stdin >"$tmp/axioms" <<'LEAN'
import Proofs.PtxProof.Compile
import Proofs.PtxProof.Amd64
#print axioms PtxProof.Amd64.add256_value
#print axioms PtxProof.compileGo_sound
#print axioms PtxProof.compileGo_complete
#print axioms PtxProof.checked_pair_agrees
#print axioms PtxProof.lowering_packed_value
#print axioms PtxProof.inputs_realizable
LEAN
for theorem in Amd64.add256_value compileGo_sound compileGo_complete checked_pair_agrees lowering_packed_value inputs_realizable; do
	grep -Ex "'PtxProof\.$theorem' (does not depend on any axioms|depends on axioms: \[(propext|Quot\.sound|propext, Quot\.sound|propext, Classical\.choice, Quot\.sound)\])" "$tmp/axioms" || {
		cat "$tmp/axioms" >&2
		echo "unexpected axioms for $theorem" >&2
		exit 1
	}
done

# Use the compiler the way the tree ships it: go tool gompile running
# the backend installed in GOTOOLDIR.
src/cmd/gompile/mkbackend.bash
# Wildcards skip _gen, so name the kernel's arithmetic oracle explicitly.
"$go" test cmd/gompile math/big math/big/_gen/kernels

src=src/math/big/_gen/kernels/add256.go
ptx=src/math/big/add256.ptx
checker=.lake/build/bin/checkptx
compile() { "$go" tool gompile -func Add "$@"; }

width=$(compile -width "$src")
[ "$width" = 8 ]
compile -o "$tmp/out.ptx" "$src"
"$checker" "$width" "$tmp/out.ptx" "$src"
cmp "$tmp/out.ptx" "$ptx"

sed 's/addc.cc.u32/add.cc.u32/' "$tmp/out.ptx" >"$tmp/broken.ptx"
if "$checker" "$width" "$tmp/broken.ptx" "$src"; then
	echo 'checker accepted a dropped incoming carry' >&2
	exit 1
fi
sed 's/bits.Add32(x\[1\], y\[1\], carry)/bits.Add32(x[1], y[1], 0)/' "$src" >"$tmp/broken.go"
if cmp -s "$src" "$tmp/broken.go"; then
	echo 'source mutation did not apply' >&2
	exit 1
fi
if compile -o "$tmp/out.ptx" "$tmp/broken.go"; then
	echo 'compiler accepted a different Go program' >&2
	exit 1
fi
# A failed compilation must leave the existing output alone.
cmp "$tmp/out.ptx" "$ptx"

# Regeneration must reproduce the checked-in PTX and change nothing else.
status() { git status --porcelain 2>/dev/null || true; }
before=$(status)
for i in 1 2; do
	"$go" generate -run gompile math/big
	cmp "$tmp/out.ptx" "$ptx"
done
if [ "$before" != "$(status)" ]; then
	echo 'regeneration changed the tree' >&2
	exit 1
fi

if command -v ptxas >/dev/null; then
	ptxas -arch=sm_86 "$tmp/out.ptx" -o "$tmp/out.cubin"
	echo 'Assembled for sm_86.'
fi
echo 'Verified source, target, and embedded PTX.'
