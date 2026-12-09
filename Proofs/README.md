# Proofs: restricted Go to NVIDIA PTX

`go tool gompile -func NAME -o file.ptx file.go` compiles an explicitly
selected per-thread function to PTX. A new function in the canonical
`uint32` subset needs no registry entry or per-function Lean code. See
`go doc cmd/gompile` for a complete source example and launch contract.
The tool does not automatically parallelize Go loops.

The following `math/big` kernels still require their exact registered sources:

* `Add`: an unrolled chain of `math/bits.Add32` on 1–32 little-endian
  `uint32` limbs (`add256.go`), compiled to a one-thread kernel.
* `MulCols`, `Carry`, `MontMul`, `MontExp`, `MillerRabin`, `MontPow`: one
  thread's work of a parallel kernel, written in a three-address subset of
  Go (`uint32` and `uint64` variables, one operator per statement, buffer
  loads and stores, `if`, counted `for`).

The command runs Lean compilers whose semantics-preservation theorems are
checked by the Lean kernel. The consumer is the build-tagged `math/big`
backend, which embeds the checked-in `src/math/big/*.ptx`.

These are **correctness results and experiments, not speedups**. The
hardware acceptance (`src/math/big/_gen/test-rtx.bash`) has passed on one
GPU, an NVIDIA GeForce RTX 3060 Ti: every route published device-computed
results, with cold and with warm sessions, so the driver accepted all six
PTX files. `montpow.ptx` (see [MontPow](#montpow-a-prototype)) is not one
of them: No GPU driver has loaded it. Separately, `ptxas` 12.9 assembled
all seven checked-in PTX files for `sm_86`; assembly is not a hardware run.
The four-word
`nat.add` route is the integration control and is on in a tagged build. The
other routes (see [Experimental routes](#experimental-routes)) are off by
default, because no crossover against the CPU has been measured.

## Layout

The Lake project is rooted at GOROOT: `lakefile.toml`, `lean-toolchain`
(Lean **4.37.0-rc1**), `lake-manifest.json`, and `Proofs.lean`, the import
entry point for the lightweight core. Run Lake from GOROOT; `/.lake/` is its
generated build directory.

| Path | Contents |
|---|---|
| `Proofs/PtxProof.lean`, `Proofs/PtxProof/{Go,Render,Compile}.lean` | Typed source, evaluator, lowering, PTX machine, renderer, byte compiler |
| `Proofs/PtxProof/Amd64.lean` | Host-word arithmetic endpoint |
| `Proofs/Kern/{Source,Sem,Ptx,Lower,Render}.lean` | Three-address subset: typed syntax and Go renderer, source semantics with bounds faults, PTX machine, lowering, PTX renderer |
| `Proofs/Kern/{Preserve,Launch,Parallel,Logic,Compile}.lean` | Single-thread preservation, launch non-interference, footprint Hoare rules, byte compiler and registry |
| `Proofs/Kern/{UserParse,UserCompile}.lean` | Reader and checked byte compiler for unregistered functions |
| `Proofs/Kern/Ast/`, `Proofs/Kern/astgen.py` | Syntax trees of the registered kernels, and the untrusted generator that wrote them |
| `Proofs/Arith/Mul/`, `Proofs/Arith/Mont/` | Arithmetic of the kernels on Lean models of their bodies |
| `Proofs/Kern/Kernels/` | End-to-end theorems for MulCols, Carry, MontMul and MontExp: syntax tree to every interleaving of the generated PTX |
| `Proofs/GompileVerified.lean` | `gompile-verified`, the backend `cmd/gompile` runs |
| `Proofs/CheckPtx.lean` | `checkptx`, an independent exact-pair checker, not a second compiler |
| `Proofs/TensorLean/` | Upstream-dependent verification; needs Mathlib and TensorLean, so it is not part of the root library (see its README) |

## Checks

With a built toolchain in `bin/`, Python 3, and
[elan](https://github.com/leanprover/elan) on PATH, from any directory:

```sh
Proofs/verify.bash               # core proofs, axiom audit, exact artifacts
python3 Proofs/TensorLean/verify.py   # pinned upstream closure and endpoints
src/math/big/_gen/test-sim.bash  # opt-in, simulated driver, needs a C compiler
src/math/big/_gen/test-gompile.bash sim # compile and run two versions of an unregistered transpose
src/math/big/_gen/test-gompile.bash hardware # same check, rejects the simulated driver
src/math/big/_gen/test-rtx.bash  # opt-in, needs an NVIDIA driver and device 0
src/math/big/_gen/bench-rtx.bash # opt-in, paired benchmarks on that device
```

`verify.bash` builds the root Lake targets, audits axioms, installs the
backend with `src/cmd/gompile/mkbackend.bash`, compiles every canonical
kernel with `go tool gompile`, checks the Go and PTX bytes against Lean's
canonical renderings, compares the output to the PTX embedded by `math/big`,
checks that a changed Go source or a changed PTX is rejected, and
regenerates twice (`go generate -run gompile math/big`) from deliberately
stale files with no drift. If `ptxas` is on PATH it also assembles each PTX
file for `sm_86`.

`test-sim.bash` builds a fake `libcuda.so.1` that interprets the PTX subset
one thread at a time, with bounds and launch-contract checks, and runs the
tagged tests on it. It exercises the host code and the kernels' contracts.
It is neither `ptxas` nor a GPU, and `test-rtx.bash` rejects it.

`test-rtx.bash` is the hardware acceptance: each route must publish
device-computed results, cold and warm, so a run that falls back to the CPU
fails. `bench-rtx.bash` then runs the shared benchmarks with and without
`-tags cuda`.

Neither Lean, a C compiler, nor CUDA tools are needed to bootstrap Go or to
build applications. Ordinary builds consume the checked-in PTX. `make.bash`
removes the tool directory, so rerun `mkbackend.bash` after it.

A tagged application build uses

```sh
GOTOOLCHAIN=local CC=/bin/false CGO_ENABLED=bindings \
GOEXPERIMENT=runtimecgopurego,cgobindings go build -tags cuda .
```

The backend dynamically opens `libcuda.so.1` and uses CUDA device ordinal 0.
Without `cuda` the CPU path is selected at build time. In the tagged
build, unsupported sizes and driver errors fall back to Go without
publishing a partial result.

The Add kernel ABI is PTX 7.1, `sm_86`, entry `add_limbs`, grid and block
both `(1,1,1)`, three u64 device pointers in order `x[N]`, `y[N]`, `z[N+1]`,
each pointing to u32 cells. `z` must not overlap either input.

The other registered kernels have the entry name in lower case. They take
their buffers as u64 device pointers to u32 cells, then scalars as u32, in source
order. A thread's coordinates are `tx = %ctaid.x*%ntid.x + %tid.x` and
`ty = %ctaid.y`. Layouts, bounds and launch contracts are in the comment at
the top of each `src/math/big/_gen/kernels/*_test.go`.

## What is formally verified?

`PtxProof.compileGo_sound` is about the compiler for `Add`:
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

### The three-address kernels

Three results exist: the compiler, the arithmetic of each kernel on a
model, and the theorems that join the two.

**Compiler.** For every well-formed kernel in the subset,
`Kern.Kernel.preserved` shows that one PTX thread of the lowered kernel,
started at its entry, performs the loads and stores of the source body in
the same order and halts in the same memory, whenever the source body
terminates without a bounds fault. `Kern.Kernel.launch` (with
`launch_confluent` and `launch_sequential`) shows that if every thread,
run alone, stays inside a read and a write footprint, and no thread writes
a cell that another reads or writes, then every interleaving of the PTX
threads terminates and all complete interleavings end in the same memory:
each thread's result on its footprint, and the initial memory elsewhere.
`Kern.compileKern_sound` and `compileKern_complete` tie this to the bytes:
For a registered name, `gompile-verified -func NAME` succeeds exactly on
the canonical Go rendering of `NAME` and prints its rendered lowering. `Kern.VecAdd.launch` is a worked example carried through all
three steps.

For an unregistered name, `Kern.User.compile_sound` connects the actual
input bytes, a well-formed syntax tree with that name, and the emitted PTX
bytes to the same single-thread preservation theorem. The reader cannot
silently drop a statement: Re-rendering the tree must reproduce the entire
input. This is a theorem about the modeled Go and PTX semantics, not a
proof that a separate implementation of Go parses or executes the source
identically. It does not establish that a new program's accesses are in
bounds or that its threads are independent. As for the registered kernels,
those are hypotheses for a launch, not consequences of compiling.

**Arithmetic.** `Proofs/Arith` models the body of each kernel below
statement by statement as a Lean function on `BitVec 32` and `BitVec 64`
and proves, under the kernels' documented bounds:

| Kernel | Endpoint | Statement |
|---|---|---|
| MulCols | `Arith.Mul.Summary.mulcols_thread_contract` | A thread's three stored words are the exact column sum; every index is exact and in bounds; other cells are unchanged |
| Carry | `Arith.Mul.Summary.carry_product`, `product` | Given such columns, a job's `nx+ny` limbs are the exact product, including the top limbs |
| MontMul | `Arith.Mont.Summary.montmul_endpoint` | For `m·m' ≡ -1 (mod 2^32)` and `A·B < m·R`: the result is below `m` and is `A·B·R⁻¹ mod m`; no u64 intermediate wraps |
| MontExp | `Arith.Mont.Summary.montexp_endpoint` | For `x < m` and `R² mod m` as supplied: the result is `x^y mod m` |
| MillerRabin | `Arith.Mont.Summary.millerrabin_endpoint` | The verdict equals `(*millerRabin).round` of `math/big/prime.go`, as transcribed, for odd `N ≥ 3` |

**End to end, for these five kernels.** `Proofs/Kern/Kernels` proves, over the
syntax trees that the compiler compiles, that each thread's body runs
without a bounds fault inside its footprint and computes what the model
computes, and carries that through the launch theorem. Each statement is
about every complete interleaving of the generated PTX threads, for a
launch whose threads have pairwise distinct `(tx, ty)` and valid,
suitably non-overlapping buffers of the contract's lengths; each also
says which cells are unchanged, and that every interleaving terminates.

| Kernel | Endpoint | Conclusion |
|---|---|---|
| MulCols | `Kern.MulCols.launch` | Each working thread's three cells of `z` are the exact column sum of its job's operands |
| Carry | `Kern.Carry.launch` | Given column sums, each job's `nx+ny` limbs are the exact product |
| MulCols then Carry | `Kern.Mul.product`, `Kern.Mul.square` | For every job, `x_j·y_j` in `nx+ny` limbs; `x` and `y` may be one buffer |
| MontMul | `Kern.MontMul.launch` | For `m·m' ≡ -1 (mod 2^32)`, slot numbers in range, `d` injective and disjoint from every source, and `A·B < m·R`: slot `d[t]` is below `m` and is `A·B·R⁻¹ mod m`; squaring is allowed |
| MontExp | `Kern.MontExp.launch` | For records with `m·m' ≡ -1 (mod 2^32)`, `x < m` and `R² mod m` as supplied: output slot `t` is `x^y mod m`, for every `y` |
| MillerRabin | `Kern.MillerRabin.launch` | For pairs naming candidate records inside `c` (pairs may share a record) and, per pair, `N·m' ≡ -1 (mod 2^32)`, `N ≥ 3`, `x < N`, `R² mod N` and `R mod N` as supplied, `k ≥ 1` and `64n+k < 2^32`: `v[t]` is 1 if `(*millerRabin).round` of `math/big/prime.go`, as transcribed, passes for `N`, `x`, `q`, `k`, and 0 otherwise; `p` and `c` are unchanged |

`compiled_launch` (and `Kern.Mul.compiled_product`) state the same for
the bytes that `compileKern` accepts and prints, and a worked launch or
`launch_complete` shows that the hypotheses can be met.

The launch hypotheses (distinct thread coordinates, every job covered,
scalar parameters, pointer parameters equal to the buffer bases,
non-overlapping buffers, the Montgomery constants, no host activity
between two launches) are assumed, not derived from the grid and block
dimensions or from the host code.

For MillerRabin the theorem is about one round as the record states it:
that `N-1 = q·2^k`, the choice of bases, the number of rounds, the
filters and the Lucas test are host code, and `scalarRound` is a
transcription of `(*millerRabin).round`, not derived from the Go source.
Nothing is claimed about primality.

Also outside the proofs: the host code of `math/big` (packing, grouping,
launch geometry, the host carry pass of the scalar multiply route, the
Montgomery constants, the product tree and its failure isolation), which
is tested against the CPU paths; the memory model's assumption of aligned,
non-wrapping, sequentially consistent cells; and acceptance of the PTX by
`ptxas` or the driver. The pinned TensorLean parser accepts those five
files; there is no TensorLean semantic bridge for them.

Neither proof establishes refinement to NVIDIA hardware. The interpretation
of rendered Go and PTX syntax, the Lean native compiler and host I/O,
pointer packing, driver calls and scheduling, NVIDIA JIT and SASS execution,
and the Go runtime remain trust boundaries.

### MontPow, a prototype

`MontPow` is a second kernel for `expBatch`, with the interface contract
of `MontExp` and another layout and method: buffers interleaved by job, a
fixed 4-bit window, and one merged multiply-reduce pass per limb. Exactly
this holds for it:

* It is a registered kernel, compiled by the same verified compiler from
  its exact source (`montpow.go` to `montpow.ptx`), so `Kernel.preserved`,
  `Kernel.launch`, `compileKern_sound`, `compileKern_complete` and
  `checked_kern_pair` apply to it, and `verify.bash` checks its artifacts
  like the others.
* Its arithmetic is **tested, not proved**: against `math/big` in Go
  (`montpow_test.go`, with the bounds and footprint its contract states)
  and differentially through the host route on the simulated driver.
  There is no model of it in `Proofs/Arith`, no end-to-end theorem in
  `Proofs/Kern/Kernels`, and the launch hypotheses of `Kernel.launch` have
  not been discharged for it.
* It is not the default: `expBatch` runs it only when the package variable
  `cudaExpMontPow` is set, which the cuda test binary does for
  `GGC_CUDA_EXP_KERNEL=montpow`.
* It is unmeasured: no GPU driver has loaded `montpow.ptx`, the hardware
  acceptance does not cover it, and there is no timing of it.

## Experimental routes

In a tagged build these package-private routes exist and are **off** unless
`cudaMulEnabled` or `cudaBatchEnabled` is set; the cuda test binary sets
both (`GGC_CUDA_ROUTES=0` keeps them off). Each has a CPU implementation
selected by build constraint in the default build, differential tests
against the scalar API, and a shared benchmark with identical names in both
builds.

| Route | Device work | Kernels |
|---|---|---|
| `nat.mul`, `nat.sqr` (1024 Words and up) | One product, a thread per column; carries on the host or on the device | MulCols, Carry |
| `mulBatch`; `mulPairsBatch` | Many full products; `(a·b)·(c·d)` with the inner products kept on the device | MulCols, Carry |
| `expBatch` | `x^y mod m` for odd `m`, `0 ≤ x < m`, `y > 0`, up to 4096 bits, a thread per item | MontExp (MontPow if selected) |
| `probablyPrimeBatch` | Miller-Rabin rounds of the filter survivors, a thread per (candidate, base); filters and Lucas on the CPU | MillerRabin |
| `modInverseBatch` | Product tree under a common odd modulus kept on the device; one inversion on the CPU; non-units isolated by gcd | MontMul |

Outputs are staged until the device work succeeds; ineligible items and
any device error use the CPU with inputs intact. A session (context,
modules, buffers) is created once per call or batch, or held by the test
binary with `GGC_CUDA_WARM=1`. The modular routes are for public data and
make no constant-time claim.

## Fork policy decisions

These tests fail in this fork and have not been weakened:

* `go test -run '^TestDependencies$' go/build` reports `math/big` imports
  `[C embed runtime/cgo]`, even with the backend disabled, because that test
  scans imports without selecting build tags. The tagged backend
  deliberately departs from upstream's dependency policy for `math/big`.
* `go test internal/copyright` reports the seven kernel sources in
  `math/big/_gen/kernels` (`add256.go`, `mulcols.go`, `carry.go`,
  `montmul.go`, `montexp.go`, `millerrabin.go`, `montpow.go`), whose bytes
  are fixed by the recognizer, and `math/big/nat_cuda_linux_amd64.go`,
  which carries the hellojensen attribution
  (`src/math/big/LICENSE.hellojensen`) instead of a Go Authors header.

`all.bash` is therefore not green. Release archives built by `cmd/distpack`
keep only the standard tools, so they do not contain `gompile-verified`.
