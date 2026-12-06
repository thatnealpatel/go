import Proofs.TensorLean.Encoding
import Frontend.Kernel
import Proofs.PtxProof.Compile

/-! Executable differential test, not an axiom or parser-correctness theorem. The
upstream instruction type has no general equality instance. Project its supported
subset to comparable data, rejecting all other instructions and operands. -/
namespace ParseCheck
open PtxSem.Semantics

private inductive Arg where
  | reg (idx : Nat)
  | imm (value : Int)
  deriving BEq

private inductive Op where
  | param (dst : Nat) (offset : Int)
  | load (dst ptr : Nat) (offset : Int)
  | store (ptr : Nat) (offset : Int) (src : Nat)
  | add (cin cout : Bool) (dst : Nat) (a b : Arg)
  | ret
  deriving BEq

private def arg : Operand B32 → Option Arg
  | .reg r => some (.reg r.idx)
  | .imm i => some (.imm i)
  | .shared _ => none

private def op : Instr → Option Op
  | .ld .param ⟨.u, .w64⟩ .w64 d (.imm k) => some (.param d.idx k)
  | .ld .global ⟨.u, .w32⟩ .w32 d (.reg r k) => some (.load d.idx r.idx k)
  | .st .global ⟨.u, .w32⟩ .w32 (.reg r k) (.reg s) => some (.store r.idx k s.idx)
  | .addc false cin cout ⟨.u, .w32⟩ d x y => return .add cin cout d.idx (← arg x) (← arg y)
  | .ret => some .ret
  | _ => none

private def check (n : Nat) (ptx : String) : Except String Unit := do
  let kernel ← Frontend.parseEntry ptx "add_limbs"
  unless kernel.params.map (fun p => (p.name, p.offset, p.size)) ==
      [("x", 0, 8), ("y", 8, 8), ("z", 16, 8)] do throw "parameter ABI mismatch"
  let code := PtxProof.Go.lower (PtxProof.Go.canonical n)
  unless kernel.prog.size == code.length do throw "instruction count mismatch"
  for (gi, i) in kernel.prog.toList.zip code, pc in [:code.length] do
    let some expected := op (TensorProgram.translate i) | throw s!"unsupported translation at {pc}"
    unless gi.guard.isNone && !gi.strong && gi.strongScope.isNone && op gi.instr == some expected do
      throw s!"instruction mismatch at {pc}"

end ParseCheck

def main : IO Unit := do
  for n in [1:33] do
    let some bytes := PtxProof.compileGo (PtxProof.canonicalGo n)
      | throw <| IO.userError s!"compiler rejected width {n}"
    let some text := String.fromUTF8? bytes | throw <| IO.userError "invalid PTX UTF-8"
    if let .error e := ParseCheck.check n text then throw <| IO.userError s!"width {n}: {e}"
    if n == 8 then
      for bad in [text.replace "addc.cc.u32" "add.cc.u32", text.replace "[%py+0]" "[%px+0]"] do
        if (ParseCheck.check n bad).isOk then throw <| IO.userError "mutation escaped detection"
  IO.println "PASS: TensorLean parsed the compiler outputs at all 32 widths; ABI and instruction operands agree."
