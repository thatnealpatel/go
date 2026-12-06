import Proofs.TensorLean.AddCarry
import Proofs.PtxProof

set_option autoImplicit false

namespace TensorCarry
open PtxSem.Semantics

/-- Relation between the kernel's one-bit carry register and TensorLean's Boolean CC.CF. -/
def CarryRelated (cc : PtxProof.Carry) (c : Bool) : Prop := cc.toNat = c.toNat

lemma effective_carry (cin : Bool) (cc : PtxProof.Carry) (c : Bool)
    (hcc : CarryRelated cc c) :
    (if cin then cc else (0 : PtxProof.Carry)).toNat = (cin && c).toNat := by
  cases cin
  · rfl
  · exact hcc

/-- The independent 33-bit datapath and the mathematical sum have identical low words. -/
theorem wideAdd_word (x y : PtxProof.Word) (cc : PtxProof.Carry) (c cin : Bool)
    (hcc : CarryRelated cc c) :
    ((PtxProof.wideAdd x y (if cin then cc else 0)).setWidth 32).toNat =
      total x.toNat y.toNat (cin && c) % 2^32 := by
  simp only [BitVec.toNat_setWidth, PtxProof.wideAdd_toNat,
    effective_carry cin cc c hcc, total]

/-- Bit 32 of the independent datapath is exactly TensorLean's unsigned carry test. -/
theorem wideAdd_carry (x y : PtxProof.Word) (cc : PtxProof.Carry) (c cin : Bool)
    (hcc : CarryRelated cc c) :
    (PtxProof.carryBit (PtxProof.wideAdd x y (if cin then cc else 0))).toNat =
      (decide (2^32 ≤ total x.toNat y.toNat (cin && c))).toNat := by
  simp only [PtxProof.carryBit, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, PtxProof.wideAdd_toNat, effective_carry cin cc c hcc]
  change (total x.toNat y.toNat (cin && c) / 2^32) % 2 = _
  rw [← (total_split x.toNat y.toNat (cin && c) x.isLt y.isLt).1]
  cases decide (2^32 ≤ total x.toNat y.toNat (cin && c)) <;> decide

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Direct checked bridge for all emitted arithmetic forms: `(cin,cout)=(false,true)`
for the first `add.cc`, `(true,true)` for subsequent `addc.cc`, and `(true,false)`
for the tail `addc` (whose operands are zero).

This compares the actual TensorLean instruction step to PtxProof's independent datapath;
it is not a refinement theorem for memory, scheduling, the whole program, or hardware. -/
theorem exec_addc_ptxproof (L : Launch 𝕜) (tid : Nat) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (cin cout : Bool) (d : Reg (.bits .w32)) (a b : Operand (.bits .w32))
    (x y : PtxProof.Word) (cc : PtxProof.Carry)
    (ha : th.eval a = .int (x.toNat : ℤ)) (hb : th.eval b = .int (y.toNat : ℤ))
    (hcc : CarryRelated cc th.carry) :
    ∃ th' : Thread 𝕜,
      exec L tid (.addc false cin cout u32 d a b) th sh = .next th' sh ∧
      th'.regs.get d = .int
        (((PtxProof.wideAdd x y (if cin then cc else 0)).setWidth 32).toNat : ℤ) ∧
      CarryRelated
        (if cout then PtxProof.carryBit (PtxProof.wideAdd x y (if cin then cc else 0)) else cc)
        th'.carry ∧
      th'.pc = th.pc + 1 := by
  refine ⟨_, exec_addc_flags_u32 L tid th sh cin cout d a b x.toNat y.toNat
    x.isLt y.isLt ha hb, ?_, ?_, rfl⟩
  · rw [wideAdd_word x y cc th.carry cin hcc]
    exact setInt_u32_get th d _
  · change (if cout then PtxProof.carryBit (PtxProof.wideAdd x y (if cin then cc else 0))
        else cc).toNat =
      (if cout then decide (2^32 ≤ total x.toNat y.toNat (cin && th.carry)) else th.carry).toNat
    cases cout
    · exact hcc
    · exact wideAdd_carry x y cc th.carry cin hcc

#print axioms wideAdd_word
#print axioms wideAdd_carry
#print axioms exec_addc_ptxproof

end TensorCarry
