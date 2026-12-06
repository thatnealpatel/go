# Checked TensorLean carry kernels

This directory proves a property of **the actual instruction semantics** in
[TensorLean/TensorLean](https://github.com/TensorLean/TensorLean/tree/8f29c13e41f527ac8c31da400b237b7041319672),
pinned to revision `8f29c13e41f527ac8c31da400b237b7041319672`. It does not replace
`addc` with a local model and then assume that model is correct.

The modules here are `Proofs.TensorLean.*`, named by path from GOROOT. They
depend on Mathlib and TensorLean, so they are deliberately not part of the
root Lake library: `lake build` in GOROOT builds only the lightweight `Proofs`
core and never fetches either dependency. Build and check them with
`verify.py` below.

## Statements

`AddCarry.lean` imports `PtxSem.Semantics.ThreadStep`. `ThreadStep` is a module;
the instruction transition function is `PtxSem.Semantics.exec`, not a relation
named `ThreadStep`.

With `B = 2^32`, bounded natural operands `x,y < B`, and Boolean input flag `c`,
`TensorCarry.total x y c = x + y + c.toNat`. The checked declarations include:

* `TensorCarry.exec_addc_raw`: unfolds the upstream rule with its actual operand
  reductions, integer casts, incoming flag, and outgoing threshold test.
* `TensorCarry.exec_addc_u32`: specializes addition with both carry modes enabled.
* `TensorCarry.addc_u32_spec`: constructs an upstream successor thread and proves
  its destination is `.int (S % B)`, its flag is `decide (B ≤ S)`, its flag's
  natural value is `S / B`, and `S % B + B * flag.toNat = S`, where
  **`S = x + y + inputCarry.toNat` in every conclusion**. The program counter
  increments by one and the returned shared state is unchanged.
* `TensorCarry.total_split`: proves the quotient/decomposition bridge using the
  bound `S < 2*B`. `total_at_boundary` explicitly checks that `S = B` means low
  word zero and carry true; the boundary test is inclusive, not strict.
* `TensorCarry.exec_addc_flags_u32`: covers arbitrary input/output flag enables.
  Disabling input carry uses zero, not the old carry; disabling output carry
  preserves the old flag.
* `TensorCarry.execG_addc_u32_spec`: lifts the both-enabled contract through the
  actual `execAccess` / `execG` wrappers for an unguarded instruction, **assuming
  explicitly** no WGMMA register clash, no TC register hazard, and no outstanding
  TC await. The wrapper's WGMMA access bookkeeping is retained.

The operand hypotheses are `th.eval a = .int x` and `th.eval b = .int y` (with
casts from the bounded naturals). They rule out noninteger/undefined operands;
register and immediate forms are not reimplemented. Aliasing the destination
with an input is permitted because both inputs are evaluated from the old
thread. The exact successor equality also specifies the other thread fields.

`PtxBridge.lean` additionally imports the independent in-tree `Proofs.PtxProof`
(`Proofs/PtxProof.lean`):

* `TensorCarry.wideAdd_word` proves its 33-bit `PtxProof.wideAdd` low word is
  `S % B`.
* `TensorCarry.wideAdd_carry` proves its `PtxProof.carryBit` is the same unsigned
  threshold flag, not an unrelated carry calculation.
* **`TensorCarry.exec_addc_ptxproof`** constructs a real TensorLean successor
  whose destination equals `wideAdd(...).setWidth 32` and whose output flag is
  related to `if cout then carryBit(...) else cc`. The relation is equality of
  the one-bit carry's and Boolean carry's natural values. Arbitrary `cin,cout`
  cover all emitted arithmetic forms: `(false,true)` for first `add.cc.u32`,
  `(true,true)` for subsequent `addc.cc.u32`, and `(true,false)` for tail
  `addc.u32` (instantiate both operands with zero). It uses the public
  `PtxProof.wideAdd_toNat` theorem, rather than assuming a compiler-to-TensorLean
  correspondence.

## Whole canonical program

**`TensorProgram.canonical_exec`** (`Program.lean`) covers every width
`1 ≤ n ≤ 32` and arbitrary input word functions `x` and `y`. It runs
`(PtxProof.Go.lower (PtxProof.Go.canonical n)).map TensorProgram.translate`,
not a locally reimplemented lowering. Every transition fetches its instruction
at the current thread PC and is a successful application of original
`PtxSem.Semantics.exec` (CTA ID zero). Starting from PC zero, the single
thread exits, and `readOutput` reads `n+1` actual device words via
`Mem.intAt?`: the words returned by `PtxProof.Go.exec`, followed by its
zero-extended carry. Decoding those words least-significant first yields
exactly `inputValue x n + inputValue y n`.

The statement constructs the launch and initial shared state explicitly.
Parameter memory has three `.w64` pointers at byte offsets 0, 8, and 16.
Global memory contains aligned `.w32` cells in disjoint byte ranges
`[64,192)`, `[192,320)`, and `[320,452)`, for 32 words from each input and
33 initially zero output words. Only the first `n` inputs of each array and
the first `n+1` output words are accessed. This includes width 1 and the carry
store at byte 448 for width 32. No semantic-step or memory-safety hypothesis
is required. The addresses do not wrap and the byte ranges do not alias.

* `Encoding.lean` maps the actual instruction constructors to TensorLean AST
  using separate `.b64` and `.b32` register banks and the actual uint32 operand
  widths and carry modes.
* `ProgramMemory.lean` proves the concrete `ld.param.u64`, `ld.global.u32`,
  and `st.global.u32` steps, following `Thread.addrIn?`, `Launch.placeOf/read`,
  `CTAShared.write`, and `Mem.load/store`. Its read-after-write and frame
  lemmas account for both `Mem.splitPair` and the overlapping-byte clear pass
  in `Mem.store`, using `Mem.rd_wr_eq` and `Mem.rd_wr_ne` from the pinned
  `Memory.lean` source. No word outside the stored cell changes.
* `ProgramSim.lean` composes these memory steps, the above carry bridge, and
  `ret`. Its register, flag, and memory invariants link the upstream run to
  `PtxProof.run`, while `Program.lean` proves the entire lowered stream stays
  within the initialized footprint. The final observation uses the upstream
  load API, not the reference-state memory.

This is a single-thread, per-instruction AST semantics theorem for a concrete
layout, not a grid or driver theorem. It does not establish hardware execution
or end-to-end equivalence of emitted PTX text and its parsed AST.

`Compiled.lean` specializes the launch to the upstream real-number instance and
composes this result with `PtxProof.compileGo_sound`: `TensorProgram.compileGo_exec`
starts from a successful byte compilation, not a hand-selected instruction list.
`ParseCheck.lean` separately runs the upstream parser on every possible output
and checks the instruction forms and parameter ABI. This is an executable test,
not a formal parser-correctness theorem.

## Trace to pinned definitions

Paths below are relative to the upstream `lean/` directory.

* `PtxSem/Semantics/Syntax.lean:521`: `Instr.addc sub cin cout t dst a b`.
  Here `sub=false` means addition; `cin` reads `CC.CF`; `cout` writes it;
  `u32` is `ITy` with sign `.u` and width `.w32` (32 bits).
* `PtxSem/Semantics/ThreadStep.lean:44,99`: `bitsOf w z` is
  `(z % 2^w.bits).toNat`; `withInt` requires successful integer extraction.
* `PtxSem/Semantics/ThreadStep.lean:680–687`: operands are reduced by `bitsOf`
  and cast to integers, `c = if cin ∧ th.carry then 1 else 0`, addition computes
  `r = x+y+c`, and the flag is `decide (2^t.width.bits ≤ r)`. The result is
  `(th.setInt d r).next`, with the flag overwritten iff `cout`.
* `PtxSem/Semantics/ThreadState.lean`: `Thread.setInt` writes integer remainder
  modulo the register width, `RegFile.set/get` update/read the `.b32` bank,
  and `Thread.next` increments `pc`. `Thread.eval` reads old registers and
  reduces immediate integers modulo the operand width.
* `PtxSem/Semantics/ThreadStep.lean:1076–1092`: `execAccess` checks hazards and
  notes WGMMA accesses; `execG` evaluates the optional guard.

The cast bridge is proved for nonnegative, bounded operands, so `Int.toNat`
never silently discards a negative input. The final sum is nonnegative and
less than `2^33`; therefore a single-bit output carry is sufficient. The
wrapping destination and the flag are derived from that same unwrapped sum.

## Reproduce

Requirements: Python 3.12+, `git`, `curl`, `elan`, installed toolchain
`leanprover/lean4:v4.37.0-rc1`, `lake` (with the toolchain's C build support), and
network access for cold dependencies.
No toolchain is installed automatically. From GOROOT:

```sh
python3 Proofs/TensorLean/verify.py
```

The script locates GOROOT two directories above itself, so it may be run from
any directory. By default it takes the independent proof sources
`Proofs/PtxProof.lean` and `Proofs/PtxProof/{Go,Render,Compile}.lean` from
GOROOT. To use another checkout, pass `--ptx-proof ROOT`, where
`ROOT/Proofs/PtxProof.lean` exists. To check only the standalone TensorLean
contract, use `--addcarry-only`; that mode does **not** check the independent
arithmetic bridge or whole-program theorem. `TENSOR_CACHE` changes the external
dependency/build cache (default `/tmp/tensorlean-4.37.0-rc1-deps`). A warm run
reuses those dependencies and Mathlib's per-user download cache. To test a truly
cold dependency/download setup without removing existing caches:

```sh
fresh=$(mktemp -d)
TENSOR_CACHE="$fresh/deps" MATHLIB_CACHE_DIR="$fresh/mathlib-downloads" \
  python3 Proofs/TensorLean/verify.py
```

The installed Lean toolchain is still a prerequisite in this cold test.

`bootstrap.py` fetches pinned GitHub source archives only if absent, checking
SHA256 on archive extraction. The TensorLean archive SHA256 is
`0fd5462c2e923a4dcdcabb8ebb5b5ebc515253d17e4c02ca83c76a8f749564e3`.
Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
(Lean/Mathlib v4.37.0-rc1); its archive SHA256 is
`c24516bf18a4ea24d2c54e1c80e020ea57370bbeac4de72c449d0bad9d3b9b1b`.
Mathlib's unchanged manifest supplies the transitive package revisions. Existing
cache directories are reused; like ordinary Lake builds, their dependency
artifacts are trusted as build inputs. The verifier additionally checks the
source SHA256 of **every TensorLean module in the actual import closure**
on every run, against `upstream-hashes.json`: 18 for `ThreadStep`, plus
six for `Frontend.Kernel` when running the full check.

Every module is compiled with `lean -R` against its source root, so its module
name is its path (for example `Proofs.TensorLean.PtxBridge` from
`Proofs/TensorLean/PtxBridge.lean`), and its `.olean` is written to the matching
path under `$TENSOR_CACHE/goroot-olean`. That directory is emptied at the start
of every run and is first in `LEAN_PATH`; the verifier also rejects any copy of
these modules elsewhere in `LEAN_PATH`. Nothing is written inside GOROOT.

The narrow build deliberately does not run the upstream project's unrelated
SMT/CVC5/whole-library build. It obtains the necessary standard Mathlib cached
artifacts and recompiles every original TensorLean module in this import
closure, without modifying any upstream Lean source. It then elaborates the
complete endpoint files with Lean 4.37.0-rc1 and `-DautoImplicit=false`; it does not
stop after a successful import or helper theorem. This workaround changes the
build scope, not any definition being proved about. The full verifier also
freshly compiles the independent proof libraries (using their own default
implicit-variable policy) and then the TensorLean bridge and program files.

The pinned TensorLean project's original toolchain is Lean 4.34.1. This bridge
instead uses the requested Lean 4.37.0-rc1 and matching Mathlib release candidate.
All 18 original TensorLean sources compile unchanged under that toolchain; no
ISA-definition port or compatibility patch is required. Upstream linter and
deprecation warnings remain visible. This is a dependency/toolchain port, not a
claim about the unbuilt portions of the original project.

The endpoints contain `#print axioms` audits. The verifier rejects axiom reports
outside `{propext, Classical.choice, Quot.sound}` (in particular `sorryAx` or
native-evaluation axioms). No `sorry`, new axiom, `native_decide`, or native
computation is used in these proofs. Successful full verification ends with
`PASS: all requested complete endpoints elaborated`.

On Lean 4.37.0-rc1 (compiler commit
`0b77e12952ad39077d80d8bd6b66d601f225c321`), both
`TensorCarry.exec_addc_ptxproof` and `TensorProgram.canonical_exec` report
exactly `[propext, Classical.choice, Quot.sound]`.
