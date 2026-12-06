import Proofs.PtxProof
import PtxSem.Semantics.Syntax

set_option autoImplicit false

namespace TensorProgram
open PtxSem.Semantics

/-- Register names are distinct within each width bank. -/
def ptrReg : PtxProof.Ptr → Reg B64
  | .px => ⟨0⟩
  | .py => ⟨1⟩
  | .pz => ⟨2⟩

def wordReg : PtxProof.Reg → Reg B32
  | .a => ⟨0⟩
  | .b => ⟨1⟩
  | .r => ⟨2⟩

def paramOffset : PtxProof.Param → Nat
  | .x => 0
  | .y => 8
  | .z => 16

def operand : PtxProof.Operand → Operand B32
  | .reg src => .reg (wordReg src)
  | .imm w => .imm (w.toNat : ℤ)

abbrev u64 : ITy := ⟨.u, .w64⟩

/-- Translation of the instruction AST shared by `Go.lower` and the PTX renderer. -/
def translate : PtxProof.Instr → Instr
  | .ldParam dst src => .ld .param u64 .w64 (ptrReg dst) (.imm (paramOffset src : ℤ))
  | .ldGlobal dst base off => .ld .global ⟨.u, .w32⟩ .w32 (wordReg dst)
      (.reg (ptrReg base) (off : ℤ))
  | .stGlobal base off src => .st .global ⟨.u, .w32⟩ .w32
      (.reg (ptrReg base) (off : ℤ)) (.reg (wordReg src))
  | .add dst a b cin cout => .addc false cin cout ⟨.u, .w32⟩
      (wordReg dst) (operand a) (operand b)
  | .ret => .ret

end TensorProgram
