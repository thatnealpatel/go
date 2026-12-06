import Proofs.Kern.Kernels.MontMul

/-! The hypotheses of `Kern.MontMul.launch` can be met.

A smallest launch: one thread, one job, one limb. Buffer `b` sits at byte
address `4096·(b+1)` and has two elements; `p[0] = 2`, `d[0] = 1`,
`m[0] = 3` and every other cell is `0`, so job 0 multiplies slot 0 by
itself into slot 1 modulo 3, with `mp = 0x55555555 = -3⁻¹ mod 2^32`.
`example_launch` instantiates `launch` on it: the theorem is not vacuous. -/
namespace Kern.MontMul.Example
open Ptx Kern.Mont Ast.MontMul
open Arith.Mont (val invPow2)

def env : BufEnv := ⟨fun b => BitVec.ofNat 64 (4096 * (b + 1)), fun _ => 2⟩

def mem : Memory :=
  fun x => if x = 4096 then 2 else if x = 16384 then 1 else if x = 20480 then 3 else 0

/-- The parameters of the launch: buffer bases, then `mp = 0x55555555`,
    `n = 1`, `jobs = 1`; thread 0 of block 0 in a grid of width 1. -/
def cfg : Config where
  param32 k := if k = 6 then 0x55555555 else 1
  param64 := env.base
  tidX := 0
  ntidX := 1
  ctaidX := 0
  ctaidY := 0

/-- One thread at the entry of the kernel. -/
def start : Launch Thread := ⟨fun _ => ⟨0, fun _ => 0, fun _ => 0, fun _ => false, false⟩, mem⟩

theorem valid : env.Valid 6 :=
  ⟨fun b hb => by simp only [env, BitVec.toNat_ofNat]; omega,
   fun b hb => by simp only [env, BitVec.toNat_ofNat]; omega⟩

private theorem job0 {t : U32} (ht : t.toNat < (1 : U32).toNat) : t = 0 :=
  BitVec.eq_of_toNat_eq (by
    have : (1 : U32).toNat = 1 := rfl
    rw [this] at ht
    show t.toNat = 0
    omega)

theorem contract : Contract env mem 1 1 where
  valid := valid
  lenA := by decide
  lenB := by decide
  lenD := by decide
  lenM := by decide
  lenP := by decide
  lenS := by decide
  s32 := by decide
  slotA t ht := by rw [job0 ht]; decide
  slotB t ht := by rw [job0 ht]; decide
  slotD t ht := by rw [job0 ht]; decide
  injD t u ht hu _ := by rw [job0 ht, job0 hu]
  neA t u ht hu := by rw [job0 ht, job0 hu]; decide
  neB t u ht hu := by rw [job0 ht, job0 hu]; decide
  apartP c hc hne := Apart.of_le valid (by decide) hc
    (by have : c ≠ 0 := hne; simp only [env, «p», BitVec.toNat_ofNat]; omega)
  apartS c hc hne := (Apart.of_le valid hc (by decide)
    (by have : c ≠ 5 := hne; simp only [env, «s», BitVec.toNat_ofNat]; omega)).symm

/-- Every run of the one-thread launch terminates, and leaves
    `2·2·R⁻¹ mod 3 = 1` (`R = 2^32`) in slot 1 of `p`. -/
theorem example_launch :
    Outcome (kernel.threads (fun _ => cfg)) 1 start (fun L =>
      val (slot env L.mem 1 1) 1 = 1) := by
  have ready : kernel.Ready env (fun _ => cfg) 1 start :=
    ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine (launch (mp := 0x55555555) ready (fun _ _ => ⟨rfl, rfl, rfl⟩) contract
    (fun i j hi hj hij => absurd (by omega : i = j) hij) (by decide)
    (fun t ht => by rw [job0 ht]; decide)).mono ?_
  intro L ⟨h, _, _⟩
  exact (h 0 (by decide) rfl (by decide)).eq.trans (by decide)

end Kern.MontMul.Example
