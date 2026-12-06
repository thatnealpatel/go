import Proofs.Kern.Kernels.MillerRabin

/-! The hypotheses of `Kern.MillerRabin.launch` can be met.

A small launch: two threads and two pairs of one limb that name the same
candidate record. Buffer `b` sits at byte address `4096·(b+1)` and has 16
elements. The one candidate record in `c` is `N = 9`, `R² mod N = 7`,
`R mod N = 4`, `q = 1`, `mp = 0xC71C71C7 = -9⁻¹ mod 2^32`, `k = 3`
(`N - 1 = 1·2^3`, `R = 2^32`). Pair 0 is (candidate 0, base 8) and pair 1
is (candidate 0, base 2); every other cell is `0`.

`example_launch` instantiates `launch` on it: the theorem is not vacuous,
both threads read the shared record, and the verdicts are `v[0] = 1`
(`8 ≡ -1 (mod 9)`: the round passes although 9 is composite) and
`v[1] = 0` (`2, 4, 7` are neither `1` nor `-1`). -/
namespace Kern.MillerRabin.Example
open Ptx Kern.Mont Ast.MillerRabin

def env : BufEnv := ⟨fun b => BitVec.ofNat 64 (4096 * (b + 1)), fun _ => 16⟩

def mem : Memory :=
  fun x => if x = 8196 then 8 else if x = 8204 then 2 else if x = 12288 then 9
    else if x = 12292 then 7 else if x = 12296 then 4 else if x = 12300 then 1
    else if x = 12304 then 0xC71C71C7 else if x = 12308 then 3 else 0

/-- The parameters of the launch: buffer bases, then `n = 1`, `pairs = 2`;
    thread `i` of block 0 in a grid of width 2. -/
def cfg (i : Nat) : Config where
  param32 k := if k = 4 then 1 else 2
  param64 := env.base
  tidX := BitVec.ofNat 32 i
  ntidX := 2
  ctaidX := 0
  ctaidY := 0

/-- Two threads at the entry of the kernel. -/
def start : Launch Thread := ⟨fun _ => ⟨0, fun _ => 0, fun _ => 0, fun _ => false, false⟩, mem⟩

theorem valid : env.Valid 4 :=
  ⟨fun b hb => by simp only [env, BitVec.toNat_ofNat]; omega,
   fun b hb => by simp only [env, BitVec.toNat_ofNat]; omega⟩

private theorem pair01 {t : U32} (ht : t.toNat < (2 : U32).toNat) : t = 0 ∨ t = 1 := by
  have : (2 : U32).toNat = 2 := rfl
  rw [this] at ht
  rcases Nat.lt_or_ge t.toNat 1 with h | h
  · exact .inl (BitVec.eq_of_toNat_eq (by show t.toNat = 0; omega))
  · exact .inr (BitVec.eq_of_toNat_eq (by show t.toNat = 1; omega))

theorem contract : Contract env mem 1 2 where
  valid := valid
  lenV := by decide
  lenP := by decide
  lenS := by decide
  cand t ht := by rcases pair01 ht with rfl | rfl <;> decide
  p32 := by decide
  c32 := by decide
  s32 := by decide
  apartVP := Apart.of_le valid (by decide) (by decide) (by decide)
  apartVC := Apart.of_le valid (by decide) (by decide) (by decide)
  apartVS := Apart.of_le valid (by decide) (by decide) (by decide)
  apartSP := (Apart.of_le valid (by decide) (by decide) (by decide)).symm
  apartSC := (Apart.of_le valid (by decide) (by decide) (by decide)).symm

/-- The two threads have different `tx`. -/
theorem distinct (i j : Nat) (hi : i < 2) (hj : j < 2) (hij : i ≠ j) :
    ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals first | exact absurd rfl hij | exact fun h => absurd h.1 (by decide)

/-- Both pairs meet the arithmetic contract. -/
theorem record0 : Record env mem 1 0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem record1 : Record env mem 1 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Every run of the two-thread launch terminates, and leaves the verdicts
    `v[0] = 1` and `v[1] = 0`. -/
theorem example_launch :
    Outcome (kernel.threads cfg) 2 start (fun L =>
      L.mem (env.addr «v» 0) = 1 ∧ L.mem (env.addr «v» 1) = 0) := by
  have ready : kernel.Ready env cfg 2 start :=
    ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine (launch (n := 1) (pairs := 2) ready (fun _ _ => ⟨rfl, rfl⟩) contract distinct).mono ?_
  intro L ⟨h, _, _, _⟩
  exact ⟨(h 0 (by decide) rfl (by decide) record0).trans (by decide),
    (h 1 (by decide) rfl (by decide) record1).trans (by decide)⟩

end Kern.MillerRabin.Example
