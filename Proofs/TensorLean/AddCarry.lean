import PtxSem.Semantics.ThreadStep
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TensorCarry
open PtxSem.Semantics

abbrev u32 : ITy := ⟨.u, .w32⟩

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]


/-- Specialize the actual upstream instruction rule, without assuming the arithmetic result. -/
theorem exec_addc_raw (L : Launch 𝕜) (tid : Nat) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (d : Reg (.bits .w32)) (a b : Operand (.bits .w32)) (x y : ℤ)
    (ha : th.eval a = .int x) (hb : th.eval b = .int y) :
    exec L tid (.addc false true true u32 d a b) th sh =
      .next { (th.setInt d
        ((bitsOf .w32 x : ℤ) + (bitsOf .w32 y : ℤ) + if th.carry then 1 else 0)).next
        with carry := decide ((2 : ℤ)^32 ≤
          (bitsOf .w32 x : ℤ) + (bitsOf .w32 y : ℤ) + if th.carry then 1 else 0) } sh := by
  simp only [exec, withInt, ha, hb, Val.bits?, true_and, Bool.false_eq_true,
    ↓reduceIte, u32, Width.bits]

/-- The single mathematical sum driving both the word and the carry flag. -/
def total (x y : ℕ) (c : Bool) : ℕ := x + y + c.toNat

lemma bitsOf_u32_nat (x : ℕ) (hx : x < 2^32) : bitsOf .w32 (x : ℤ) = x := by
  have hx' : (x : ℤ) < 2^32 := by exact_mod_cast hx
  change ((x : ℤ) % 2^32).toNat = x
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg x) hx']
  simp

lemma total_cast (x y : ℕ) (c : Bool) :
    (total x y c : ℤ) = (x : ℤ) + (y : ℤ) + if c then 1 else 0 := by
  cases c <;> simp [total, Nat.cast_add]

/-- The u32 `addc.cc` rule, including the input carry in the same sum as the output flag. -/
theorem exec_addc_u32 (L : Launch 𝕜) (tid : Nat) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (d : Reg (.bits .w32)) (a b : Operand (.bits .w32)) (x y : ℕ)
    (hx : x < 2^32) (hy : y < 2^32)
    (ha : th.eval a = .int (x : ℤ)) (hb : th.eval b = .int (y : ℤ)) :
    exec L tid (.addc false true true u32 d a b) th sh =
      .next { (th.setInt d (total x y th.carry : ℤ)).next
        with carry := decide (2^32 ≤ total x y th.carry) } sh := by
  rw [exec_addc_raw L tid th sh d a b (x : ℤ) (y : ℤ) ha hb,
    bitsOf_u32_nat x hx, bitsOf_u32_nat y hy, ← total_cast]
  congr 2
  norm_cast

/-- All addition flag modes: first `add.cc`, intermediate `addc.cc`, and final `addc`.
`cin` enables reading `CC.CF`; `cout` enables writing it. -/
theorem exec_addc_flags_u32 (L : Launch 𝕜) (tid : Nat) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (cin cout : Bool) (d : Reg (.bits .w32)) (a b : Operand (.bits .w32)) (x y : ℕ)
    (hx : x < 2^32) (hy : y < 2^32)
    (ha : th.eval a = .int (x : ℤ)) (hb : th.eval b = .int (y : ℤ)) :
    exec L tid (.addc false cin cout u32 d a b) th sh =
      .next { (th.setInt d (total x y (cin && th.carry) : ℤ)).next with
        carry := if cout then decide (2^32 ≤ total x y (cin && th.carry)) else th.carry } sh := by
  cases cin <;> cases hc : th.carry <;> cases cout <;>
    simp [exec, withInt, ha, hb, Val.bits?, u32, bitsOf_u32_nat x hx,
      bitsOf_u32_nat y hy, total, hc, Width.bits, Nat.cast_add]
  all_goals norm_cast
  omega

/-- There is at most one carry, and it is precisely the quotient of the same sum. -/
theorem total_split (x y : ℕ) (c : Bool) (hx : x < 2^32) (hy : y < 2^32) :
    (decide (2^32 ≤ total x y c)).toNat = total x y c / 2^32 ∧
    total x y c % 2^32 + 2^32 * (decide (2^32 ≤ total x y c)).toNat = total x y c := by
  have hbound : total x y c < 2 * 2^32 := by
    cases c <;> simp [total] <;> omega
  by_cases hc : 2^32 ≤ total x y c
  · simp only [hc, decide_true, Bool.toNat_true]
    omega
  · simp only [hc, decide_false, Bool.toNat_false]
    omega

omit [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
lemma setInt_u32_get (th : Thread 𝕜) (d : Reg (.bits .w32)) (n : ℕ) :
    (th.setInt d (n : ℤ)).regs.get d = .int ((n % 2^32 : ℕ) : ℤ) := by
  simp [Thread.setInt, Thread.set, RegFile.get, RegFile.set, upd, Width.bits, Int.natCast_emod]

/-- Construct an actual upstream step and expose the ripple-carry arithmetic contract. -/
theorem addc_u32_spec (L : Launch 𝕜) (tid : Nat) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (d : Reg (.bits .w32)) (a b : Operand (.bits .w32)) (x y : ℕ)
    (hx : x < 2^32) (hy : y < 2^32)
    (ha : th.eval a = .int (x : ℤ)) (hb : th.eval b = .int (y : ℤ)) :
    ∃ th' : Thread 𝕜,
      exec L tid (.addc false true true u32 d a b) th sh = .next th' sh ∧
      th'.regs.get d = .int ((total x y th.carry % 2^32 : ℕ) : ℤ) ∧
      th'.carry = decide (2^32 ≤ total x y th.carry) ∧
      th'.carry.toNat = total x y th.carry / 2^32 ∧
      total x y th.carry % 2^32 + 2^32 * th'.carry.toNat = total x y th.carry ∧
      th'.pc = th.pc + 1 := by
  refine ⟨_, exec_addc_u32 L tid th sh d a b x y hx hy ha hb, ?_, rfl, ?_, ?_, rfl⟩
  · exact setInt_u32_get th d (total x y th.carry)
  · exact (total_split x y th.carry hx hy).1
  · exact (total_split x y th.carry hx hy).2

/-- At the threshold itself the wrapped word is zero and the carry is one, not zero. -/
theorem total_at_boundary (x y : ℕ) (c : Bool) (h : total x y c = 2^32) :
    total x y c % 2^32 = 0 ∧ decide (2^32 ≤ total x y c) = true := by
  simp [h]

/-- Lift the arithmetic contract through the real access-hazard and guard wrappers.
The instruction is unguarded. Absence of outstanding WGMMA/TC hazards is explicit;
we do not erase these premises or replace the semantics by an arithmetic model. -/
theorem execG_addc_u32_spec (L : Launch 𝕜) (tid : Nat) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (d : Reg (.bits .w32)) (a b : Operand (.bits .w32)) (x y : ℕ)
    (hx : x < 2^32) (hy : y < 2^32)
    (ha : th.eval a = .int (x : ℤ)) (hb : th.eval b = .int (y : ℤ))
    (hclash : th.wg.clash (.addc false true true u32 d a b) = false)
    (hhazard : th.tc.hazard (.addc false true true u32 d a b) = false)
    (hawaits : th.tc.awaits tid (.addc false true true u32 d a b) sh.inflight = false) :
    ∃ th' : Thread 𝕜,
      execG L tid { instr := .addc false true true u32 d a b } th sh = .next th' sh ∧
      th'.regs.get d = .int ((total x y th.carry % 2^32 : ℕ) : ℤ) ∧
      th'.carry = decide (2^32 ≤ total x y th.carry) ∧
      th'.carry.toNat = total x y th.carry / 2^32 ∧
      total x y th.carry % 2^32 + 2^32 * th'.carry.toNat = total x y th.carry ∧
      th'.pc = th.pc + 1 := by
  obtain ⟨t, ht, hword, hcarry, hquot, hsplit, hpc⟩ :=
    addc_u32_spec L tid th sh d a b x y hx hy ha hb
  refine ⟨{ t with wg := t.wg.note (.addc false true true u32 d a b) },
    ?_, hword, hcarry, hquot, hsplit, hpc⟩
  simp only [execG, execAccess, hclash, hhazard, hawaits, Bool.false_eq_true, ↓reduceIte, ht]

#print axioms exec_addc_u32
#print axioms exec_addc_flags_u32
#print axioms total_split
#print axioms addc_u32_spec
#print axioms total_at_boundary
#print axioms execG_addc_u32_spec

end TensorCarry
