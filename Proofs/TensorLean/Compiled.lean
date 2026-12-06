import Proofs.TensorLean.Program
import Proofs.PtxProof.Compile

/-! End-to-end statement for successful byte compilations. `render` connects
these bytes to the selected instructions; interpreting the PTX text as that
instruction sequence is tested separately, not assumed as a parser theorem. -/
namespace TensorProgram

open PtxProof

/-- The compiler accepts only canonical source files. Its bytes render an
instruction list whose translation runs from PC zero with upstream TensorLean
steps, exits, and leaves the source results in the actual global memory image.
The field is instantiated with the upstream real-number instance, and the
image layout is the concrete disjoint allocation used by `canonical_exec`. -/
theorem compileGo_exec {source target : ByteArray} (success : compileGo source = some target) :
    ∃ n, 1 ≤ n ∧ n ≤ 32 ∧ source = canonicalGo n ∧
      target = (render (Go.lower (Go.canonical n))).toUTF8 ∧
      ∀ x y : Limbs, ∃ t sh,
        Fetched (launch params) ((Go.lower (Go.canonical n)).map translate)
          (initialThread (𝕜 := ℝ)) (initialShared x y) t sh ∧
        t.status = .exited ∧
        readOutput sh.global (n+1) = some ((Go.exec (Go.canonical n) x y).1 ++
          [(Go.exec (Go.canonical n) x y).2]) ∧
        (readOutput sh.global (n+1)).map decode = some (inputValue x n + inputValue y n) := by
  obtain ⟨n, pos, bound, hs, ht, _⟩ := compileGo_sound success
  exact ⟨n, pos, bound, hs, ht, canonical_exec (𝕜 := ℝ) n pos bound⟩

#print axioms compileGo_exec

end TensorProgram
