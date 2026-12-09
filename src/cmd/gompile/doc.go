// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

/*
Gompile compiles the canonical Go kernel subset to PTX.

Usage:

	go tool gompile -func name -o file.ptx file.go
	go tool gompile -func Add -width file.go

For an unregistered name, the input is a file containing one function in
package kernels. Each invocation computes one GPU thread's work. For example:

	package kernels

	func Scale(tx, ty uint32, dst, src []uint32, n, factor uint32) {
		v := uint32(0)
		if tx < n {
			v = src[tx]
			v = v * factor
			dst[tx] = v
		}
	}

With that spelling (including tabs and the final newline), running

	go tool gompile -func Scale -o scale.ptx scale.go

produces an sm_86 PTX module with the entry gompile_Scale. The caller
supplies the buffers as device pointers followed by the uint32 scalars.
For this example, launch a single row of threads covering [0, n), with
at least n cells in each buffer and no overlap between src and dst.
The compiler does not insert bounds checks, choose the grid, copy data,
or launch the kernel.

The user language is a small canonical subset of Go, not arbitrary
Go accepted by gofmt. Use the parameter order tx, ty uint32, then
[]uint32 buffers, then uint32 scalars. The pointers (8 bytes each) and
scalars (4 bytes each) must fit in 4352 bytes. Use distinct ASCII identifiers;
blank, predeclared, and init names are reserved. Declare locals at the
start with x := uint32(decimal). Assign to a local, load or store a buffer
element, or branch using if or if-else. Expressions have one operator:
+, -, *, &, |, ^, comparisons, or shifts of a variable by a literal below
32. A binary operation or comparison needs at least one variable. Literals
are unsigned decimal uint32 values; literal indices must fit a signed
32-bit int. Loops, calls, imports, comments, and extra blank lines are not
supported. For a block of (bx, 1, 1), tx is %ctaid.x*bx + %tid.x and ty
is %ctaid.y.

The built-in names keep their exact source and PTX contracts.

For Add there are 32 canonical sources, each an unrolled
math/bits.Add32 chain of 1 to 32 limbs, compiled to a one-thread kernel.

VecAdd, MulCols, Carry, MontMul, MontExp, MillerRabin, and MontPow each have
one canonical source, a function

	func Name(tx, ty uint32, buffers... []uint32, scalars... uint32)

whose body is the work of the thread at coordinates (tx, ty), written
with uint32 and uint64 variables, one operator per statement, buffer
loads and stores, if, if-else, and counted for loops. The PTX entry is
the lower-case name; its parameters are the buffers as u64 device
pointers and then the scalars as u32, in source order.

With -o, gompile writes the PTX for the kernel to the named file. The
output is published only after compilation succeeds; on failure an
existing output file is left unchanged. With -width, gompile prints the
validated limb count of an Add source instead of writing PTX.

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
