// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

/*
Gompile compiles the canonical Go kernel subset to PTX.

Usage:

	go tool gompile -func Add -o file.ptx file.go
	go tool gompile -func Add -width file.go

The input must be byte for byte one of 32 canonical sources, each a
package kernels with an unrolled math/bits.Add32 chain of 1 to 32 limbs.
Gompile does not parse general Go.

With -o, gompile writes the PTX for Add to the named file. The output
is published only after compilation succeeds; on failure an existing
output file is left unchanged. With -width, gompile prints the validated
limb count instead of writing PTX.

Gompile is only a front end. Source recognition, instruction selection
and rendering are done by gompile-verified, an executable built by Lean
from the proofs rooted at $GOROOT, which gompile runs from the tool
directory reported by 'go env GOTOOLDIR'.

Building gompile-verified is a separate maintainer operation, not part
of make.bash, and is not needed to build Go or programs using math/big,
which embeds the checked-in PTX. With Lake installed, run

	$GOROOT/src/cmd/gompile/mkbackend.bash

to run 'lake build gompile-verified' in $GOROOT and install the result
into that tree's GOTOOLDIR. make.bash removes the tool directory,
so run it again after rebuilding the toolchain.
*/
package main
