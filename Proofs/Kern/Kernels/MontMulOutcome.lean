import Proofs.Kern.Parallel

/-! What the launch theorems of the Montgomery kernels conclude about the
interleavings of a launch. -/
namespace Kern.Mont
open Ptx

/-- Every interleaving of the launch `L₀` of the threads `S` has at most
    `bound` steps and is complete (every thread executed `ret`) or can take
    another step, and every complete interleaving ends in a state
    satisfying `good`. -/
def Outcome (S : Nat → System Thread) (N : Nat) (L₀ : Launch Thread)
    (good : Launch Thread → Prop) : Prop :=
  ∃ bound, ∀ {steps : Nat} {L : Launch Thread}, LSteps S N steps L₀ L →
    steps ≤ bound ∧
    ((∀ i, i < N → (L.thr i).halted = true) ∨ ∃ L', LStep S N L L') ∧
    ((∀ i, i < N → (L.thr i).halted = true) → good L)

theorem Outcome.mono {S : Nat → System Thread} {N : Nat} {L₀ : Launch Thread}
    {good good' : Launch Thread → Prop} (h : Outcome S N L₀ good)
    (hg : ∀ L, good L → good' L) : Outcome S N L₀ good' := by
  obtain ⟨bound, hl⟩ := h
  exact ⟨bound, fun hs => ⟨(hl hs).1, (hl hs).2.1, fun done => hg _ ((hl hs).2.2 done)⟩⟩

end Kern.Mont
