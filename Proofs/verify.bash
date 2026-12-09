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
lake build Proofs.PtxProof.Amd64 Proofs.Kern.UserParseTest
python3 -B Proofs/test_checkptx.py
python3 -B Proofs/test_compile.py

# A successful Lean build alone would also accept sorry. Audit the
# dependencies of the compiler, arithmetic, and realizability theorems.
lake env lean --stdin >"$tmp/axioms" <<'LEAN'
import Proofs
import Proofs.PtxProof.Amd64
#print axioms PtxProof.Amd64.add256_value
#print axioms PtxProof.compileGo_sound
#print axioms PtxProof.compileGo_complete
#print axioms PtxProof.checked_pair_agrees
#print axioms PtxProof.lowering_packed_value
#print axioms PtxProof.inputs_realizable
#print axioms Kern.Kernel.preserved
#print axioms Kern.Kernel.launch
#print axioms Kern.Kernel.launch_confluent
#print axioms Kern.Kernel.launch_sequential
#print axioms Kern.compileKern_sound
#print axioms Kern.User.compile_sound
#print axioms Kern.compileKern_complete
#print axioms Kern.checked_kern_pair
#print axioms Kern.VecAdd.launch
#print axioms Kern.MulCols.launch
#print axioms Kern.MulCols.compiled_launch
#print axioms Kern.Carry.launch
#print axioms Kern.Carry.compiled_launch
#print axioms Kern.Mul.product
#print axioms Kern.Mul.square
#print axioms Kern.Mul.compiled_product
#print axioms Kern.MontMul.launch
#print axioms Kern.MontMul.compiled_launch
#print axioms Kern.MontExp.launch
#print axioms Kern.MontExp.compiled_launch
#print axioms Kern.MillerRabin.launch
#print axioms Kern.MillerRabin.compiled_launch
#print axioms Arith.Mul.Summary.mulcols_thread_contract
#print axioms Arith.Mul.Summary.carry_product
#print axioms Arith.Mul.Summary.product
#print axioms Arith.Mul.Summary.product_sequential
#print axioms Arith.Mont.Summary.montmul_endpoint
#print axioms Arith.Mont.Summary.montexp_endpoint
#print axioms Arith.Mont.Summary.millerrabin_endpoint
#print axioms Arith.Mont.Summary.millerrabin_strong_condition
LEAN
theorems=(
	PtxProof.Amd64.add256_value
	PtxProof.compileGo_sound
	PtxProof.compileGo_complete
	PtxProof.checked_pair_agrees
	PtxProof.lowering_packed_value
	PtxProof.inputs_realizable
	Kern.Kernel.preserved
	Kern.Kernel.launch
	Kern.Kernel.launch_confluent
	Kern.Kernel.launch_sequential
	Kern.compileKern_sound
	Kern.User.compile_sound
	Kern.compileKern_complete
	Kern.checked_kern_pair
	Kern.VecAdd.launch
	Kern.MulCols.launch
	Kern.MulCols.compiled_launch
	Kern.Carry.launch
	Kern.Carry.compiled_launch
	Kern.Mul.product
	Kern.Mul.square
	Kern.Mul.compiled_product
	Kern.MontMul.launch
	Kern.MontMul.compiled_launch
	Kern.MontExp.launch
	Kern.MontExp.compiled_launch
	Kern.MillerRabin.launch
	Kern.MillerRabin.compiled_launch
	Arith.Mul.Summary.mulcols_thread_contract
	Arith.Mul.Summary.carry_product
	Arith.Mul.Summary.product
	Arith.Mul.Summary.product_sequential
	Arith.Mont.Summary.montmul_endpoint
	Arith.Mont.Summary.montexp_endpoint
	Arith.Mont.Summary.millerrabin_endpoint
	Arith.Mont.Summary.millerrabin_strong_condition
)
for theorem in "${theorems[@]}"; do
	grep -Fx -e "'$theorem' does not depend on any axioms" \
		-e "'$theorem' depends on axioms: [propext]" \
		-e "'$theorem' depends on axioms: [Quot.sound]" \
		-e "'$theorem' depends on axioms: [propext, Quot.sound]" \
		-e "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" \
		"$tmp/axioms" || {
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

# The kernels compiled by name: the compiler reproduces the checked-in
# PTX, the pair checker accepts exactly that pair, and a changed PTX or
# a changed Go source is rejected.
kernels=(MulCols Carry MontMul MontExp MillerRabin MontPow)
for name in "${kernels[@]}"; do
	entry=$(echo "$name" | tr A-Z a-z)
	ksrc=src/math/big/_gen/kernels/$entry.go
	kptx=src/math/big/$entry.ptx
	"$go" tool gompile -func "$name" -o "$tmp/$entry.ptx" "$ksrc"
	cmp "$tmp/$entry.ptx" "$kptx"
	"$checker" -func "$name" "$tmp/$entry.ptx" "$ksrc"

	# Turn the first store into a load of the same cell.
	sed '0,/st.global.u32 \[%a\], \(%r[0-9]*\);/s//ld.global.u32 \1, [%a];/' "$kptx" >"$tmp/broken.ptx"
	if cmp -s "$kptx" "$tmp/broken.ptx"; then
		echo "$name: PTX mutation did not apply" >&2
		exit 1
	fi
	if "$checker" -func "$name" "$tmp/broken.ptx" "$ksrc"; then
		echo "$name: checker accepted a dropped store" >&2
		exit 1
	fi
	sed '0,/ + /s// - /' "$ksrc" >"$tmp/broken.go"
	if cmp -s "$ksrc" "$tmp/broken.go"; then
		echo "$name: source mutation did not apply" >&2
		exit 1
	fi
	if "$go" tool gompile -func "$name" -o "$tmp/$entry.ptx" "$tmp/broken.go"; then
		echo "$name: compiler accepted a different Go program" >&2
		exit 1
	fi
	cmp "$tmp/$entry.ptx" "$kptx"
done

# Regeneration must recreate every checked-in PTX and change nothing
# else. Each file is first made stale, so that a generator that leaves
# its output alone does not pass.
status() { git status --porcelain 2>/dev/null || true; }
before=$(status)
all=(add256 mulcols carry montmul montexp millerrabin montpow)
restore() {
	for entry in "${all[@]}"; do
		if [ -f "$tmp/keep/$entry.ptx" ]; then
			cp "$tmp/keep/$entry.ptx" "src/math/big/$entry.ptx"
		fi
	done
	rm -rf "$tmp"
}
mkdir "$tmp/keep"
trap restore EXIT
for entry in "${all[@]}"; do
	cp -p "src/math/big/$entry.ptx" "$tmp/keep/$entry.ptx"
done
for i in 1 2; do
	for entry in "${all[@]}"; do
		echo '// stale' >>"src/math/big/$entry.ptx"
	done
	"$go" generate -run gompile math/big
	for entry in "${all[@]}"; do
		cmp "$tmp/keep/$entry.ptx" "src/math/big/$entry.ptx"
	done
done
if [ "$before" != "$(status)" ]; then
	echo 'regeneration changed the tree' >&2
	exit 1
fi

if command -v ptxas >/dev/null; then
	for entry in "${all[@]}"; do
		ptxas -arch=sm_86 "src/math/big/$entry.ptx" -o "$tmp/$entry.cubin"
	done
	echo 'Assembled for sm_86.'
fi
echo 'Verified source, target, and embedded PTX.'
