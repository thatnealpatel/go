import Proofs.Kern.Kernels.MontExp

/-! The hypotheses of `Kern.MontExp.launch` can be met.

A smallest launch: one thread, one job, one limb, one exponent limb.
Buffer `b` sits at byte address `4096·(b+1)` and has eight elements. The
record in `c` is `m = 3`, `R² mod m = 1`, `x = 2`, `y = 5`,
`mp = 0x55555555 = -3⁻¹ mod 2^32`; every other cell is `0`.
`example_launch` instantiates `launch` on it: the theorem is not vacuous,
and the output is `2^5 mod 3 = 2`. -/
namespace Kern.MontExp.Example
open Ptx Kern.Mont Ast.MontExp
open Arith.Mont (val)

def env : BufEnv := ⟨fun b => BitVec.ofNat 64 (4096 * (b + 1)), fun _ => 8⟩

def mem : Memory :=
  fun x => if x = 8192 then 3 else if x = 8196 then 1 else if x = 8200 then 2
    else if x = 8204 then 5 else if x = 8208 then 0x55555555 else 0

/-- The parameters of the launch: buffer bases, then `n = 1`, `e = 1`,
    `jobs = 1`; thread 0 of block 0 in a grid of width 1. -/
def cfg : Config where
  param32 _ := 1
  param64 := env.base
  tidX := 0
  ntidX := 1
  ctaidX := 0
  ctaidY := 0

/-- One thread at the entry of the kernel. -/
def start : Launch Thread := ⟨fun _ => ⟨0, fun _ => 0, fun _ => 0, fun _ => false, false⟩, mem⟩

theorem valid : env.Valid 3 :=
  ⟨fun b hb => by simp only [env, BitVec.toNat_ofNat]; omega,
   fun b hb => by simp only [env, BitVec.toNat_ofNat]; omega⟩

private theorem job0 {t : U32} (ht : t.toNat < (1 : U32).toNat) : t = 0 :=
  BitVec.eq_of_toNat_eq (by
    have : (1 : U32).toNat = 1 := rfl
    rw [this] at ht
    show t.toNat = 0
    omega)

theorem contract : Contract env 1 1 1 where
  valid := valid
  n1 := by decide
  lenC := by decide
  lenS := by decide
  lenZ := by decide
  c32 := by decide
  s32 := by decide
  z32 := by decide
  ops32 := by decide
  apartCS := Apart.of_le valid (by decide) (by decide) (by decide)
  apartCZ := (Apart.of_le valid (by decide) (by decide) (by decide)).symm
  apartSZ := (Apart.of_le valid (by decide) (by decide) (by decide)).symm

/-- Every run of the one-thread launch terminates, and leaves
    `2^5 mod 3 = 2` in output slot 0. -/
theorem example_launch :
    Outcome (kernel.threads (fun _ => cfg)) 1 start (fun L =>
      val (output env L.mem 1 0) 1 = 2) := by
  have ready : kernel.Ready env (fun _ => cfg) 1 start :=
    ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine (launch (n := 1) (e := 1) (jobs := 1) ready (fun _ _ => ⟨rfl, rfl, rfl⟩) contract
    (fun i j hi hj hij => absurd (by omega : i = j) hij)
    (fun t ht => by rw [job0 ht]; exact ⟨by decide, by decide, by decide⟩)).mono ?_
  intro L ⟨h, _, _⟩
  exact (h 0 (by decide) rfl (by decide)).trans (by decide)

end Kern.MontExp.Example
