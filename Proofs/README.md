# Proofs: restricted Go to NVIDIA PTX

`cmd/gompile` compiles one Go kernel family: an unrolled chain of
`math/bits.Add32` on 1–32 little-endian `uint32` limbs, in the exact spelling
of `src/math/big/_gen/kernels/add256.go`. The command runs the Lean compiler
whose semantics-preservation theorem is checked by the Lean kernel. Its
consumer is the build-tagged `math/big` backend, which embeds the checked-in
`src/math/big/add256.ptx`.

This is a **correctness result, not a speedup**. The native path handles
addition of magnitudes that each occupy exactly four `big.Word`s on amd64,
with a ninth u32 output for carry. It launches one CUDA thread. It does not
offload `Mul`, arbitrary Go code, or all of `Int.Add`.

## Layout

The Lake project is rooted at GOROOT: `lakefile.toml`, `lean-toolchain`
(Lean **4.37.0-rc1**), `lake-manifest.json`, and `Proofs.lean`, the import
entry point for the lightweight core. Run Lake from GOROOT; `/.lake/` is its
generated build directory.

| Path | Contents |
|---|---|
| `Proofs/PtxProof.lean`, `Proofs/PtxProof/{Go,Render,Compile}.lean` | Typed source, evaluator, lowering, PTX machine, renderer, byte compiler |
| `Proofs/PtxProof/Amd64.lean` | Host-word arithmetic endpoint |
| `Proofs/GompileVerified.lean` | `gompile-verified`, the backend `cmd/gompile` runs |
| `Proofs/CheckPtx.lean` | `checkptx`, an independent exact-pair checker, not a second compiler |
| `Proofs/TensorLean/` | Upstream-dependent verification; needs Mathlib and TensorLean, so it is not part of the root library (see its README) |

## Checks

With a built toolchain in `bin/`, Python 3, and
[elan](https://github.com/leanprover/elan) on PATH, from any directory:

```sh
Proofs/verify.bash               # core proofs, axiom audit, exact artifacts
python3 Proofs/TensorLean/verify.py   # pinned upstream closure and endpoints
src/math/big/_gen/test-rtx.bash  # opt-in, needs an NVIDIA driver and device 0
```

`verify.bash` builds the root Lake targets, audits axioms, installs the
backend with `src/cmd/gompile/mkbackend.bash`, compiles the canonical kernel
with `go tool gompile`, checks both the Go and PTX bytes against Lean's
canonical renderings, compares the output to the PTX embedded by `math/big`,
checks that dropping carry propagation from the Go or the PTX is rejected,
and regenerates twice (`go generate -run gompile math/big`) with no drift.
If `ptxas` is on PATH it also assembles the PTX for `sm_86`.

Neither Lean, a C compiler, nor CUDA tools are needed to bootstrap Go or to
build applications. Ordinary builds consume the checked-in PTX. `make.bash`
removes the tool directory, so rerun `mkbackend.bash` after it.

A tagged application build uses

```sh
GOTOOLCHAIN=local CC=/bin/false CGO_ENABLED=bindings \
GOEXPERIMENT=runtimecgopurego,cgobindings go build -tags bigcuda .
```

The backend dynamically opens `libcuda.so.1` and uses CUDA device ordinal 0.
Without `bigcuda` the CPU path is selected at build time. In the tagged
build, unsupported sizes and driver errors fall back to Go without
publishing a partial result.

The kernel ABI is PTX 7.1, `sm_86`, entry `add_limbs`, grid and block both
`(1,1,1)`, three u64 device pointers in order `x[N]`, `y[N]`, `z[N+1]`, each
pointing to u32 cells. `z` must not overlap either input.

## What is formally verified?

`PtxProof.compileGo_sound` is about the function the command actually runs:
for **every successful compilation**, the input is the rendering of a typed
Go-subset program, and the output is the rendering of its lowered PTX. For
every valid initial state, that PTX halts and writes the same limbs and
carry as executing the Go assignments and bare return.
`PtxProof.compileGo_complete` gives the converse acceptance guarantee for
canonical inputs of every supported width. The Go command forwards
arguments and publishes output atomically; it contains no second
implementation of the compiler.

`PtxProof.Amd64.add256_value` carries the numeric result across the
adapter's modeled u64-to-u32 split and u32-to-u64 join. This checks the
shifts, truncations, and bitwise ORs, not execution of the host Go adapter
or CUDA calls.

`checkptx` is a separate exact artifact checker
(`PtxProof.checked_pair_agrees`), not a general PTX verifier. Exact source
spelling is a deliberate limit: exactly 32 byte strings are accepted, one
per limb count, and even a comment, license header, or whitespace change is
rejected rather than normalized by an unverified Go parser.

`TensorProgram.compileGo_exec` connects every successful byte compilation
to PC-fetched `exec` steps of the pinned TensorLean semantics, exit, and
exact output, for all inputs and widths on one fixed, disjoint buffer
layout. Arbitrary hardware allocation addresses are not covered by that
theorem. The all-width parser comparison (`ParseCheck`) is an executable
cross-check, not a theorem about the parser.

Neither proof establishes refinement to NVIDIA hardware. The interpretation
of rendered Go and PTX syntax, the Lean native compiler and host I/O,
pointer packing, driver calls and scheduling, NVIDIA JIT and SASS execution,
and the Go runtime remain trust boundaries.

## Fork policy decisions

These tests fail in this fork and have not been weakened:

* `go test -run '^TestDependencies$' go/build` reports `math/big` imports
  `[C embed runtime/cgo]`, even with the backend disabled, because that test
  scans imports without selecting build tags. The tagged backend
  deliberately departs from upstream's dependency policy for `math/big`.
* `go test internal/copyright` reports `math/big/_gen/kernels/add256.go`,
  whose bytes are fixed by the recognizer, and
  `math/big/nat_cuda_linux_amd64.go`, which carries the hellojensen
  attribution (`src/math/big/LICENSE.hellojensen`) instead of a Go Authors
  header.

`all.bash` is therefore not green. Release archives built by `cmd/distpack`
keep only the standard tools, so they do not contain `gompile-verified`.
