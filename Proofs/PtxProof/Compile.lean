import Proofs.PtxProof.Render

namespace PtxProof

private def widths : List Nat := List.range' 1 32

private theorem mem_widths (n : Nat) : n ∈ widths ↔ 1 ≤ n ∧ n ≤ 32 := by
  simp only [widths, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨n - 1, by omega, by omega⟩

/-- Recognize an exact canonical Go source file and return its limb width. -/
def recognizeGo (source : ByteArray) : Option Nat :=
  widths.find? (fun n => decide (source.data = (canonicalGo n).data))

theorem recognizeGo_sound {source : ByteArray} {n : Nat}
    (h : recognizeGo source = some n) :
    1 ≤ n ∧ n ≤ 32 ∧ source = canonicalGo n := by
  unfold recognizeGo at h
  obtain ⟨positive, bounded⟩ := (mem_widths n).mp (List.mem_of_find?_eq_some h)
  have matched := List.find?_some h
  exact ⟨positive, bounded, ByteArray.ext (of_decide_eq_true matched)⟩

/-- Compile only exact renderings of the canonical Go programs for 1..32 limbs.
    Success renders the PTX instructions selected from the recognized source AST. -/
def compileGo (source : ByteArray) : Option ByteArray :=
  (recognizeGo source).map (fun n => (render (Go.lower (Go.canonical n))).toUTF8)

/-- Every successful byte compilation identifies an in-range canonical source and
    its exact lowered target. In the models, that target returns the source's
    results and its output buffer decodes to the sum of the input buffers. -/
theorem compileGo_sound {source target : ByteArray} (compiled : compileGo source = some target) :
    ∃ n, 1 ≤ n ∧ n ≤ 32 ∧ source = canonicalGo n ∧
      target = (render (Go.lower (Go.canonical n))).toUTF8 ∧
      ∀ {p : Params} {s : State} {x y : Limbs},
        ValidLayout p n → s.halted = false → Initialized p n s x y →
        let src := Go.exec (Go.canonical n) x y
        let final := run p s (Go.lower (Go.canonical n))
        final.halted = true ∧ readWords final.mem (p .z) n = src.1 ∧
          final.mem (limbAddr (p .z) n) = src.2 ∧
          decode (readWords final.mem (p .z) (n+1)) =
            decode (readWords s.mem (p .x) n) + decode (readWords s.mem (p .y) n) := by
  cases h : recognizeGo source with
  | none => simp [compileGo, h] at compiled
  | some n =>
    obtain ⟨positive, bounded, hs⟩ := recognizeGo_sound h
    have ht : target = (render (Go.lower (Go.canonical n))).toUTF8 := by
      simpa [compileGo, h] using compiled.symm
    have checked : matchesPair n target source = true :=
      (matchesPair_iff n target source).mpr ⟨congrArg ByteArray.data hs, congrArg ByteArray.data ht⟩
    refine ⟨n, positive, bounded, hs, ht, ?_⟩
    intro p s x y layout alive input
    obtain ⟨stop, words, carry⟩ := (checked_pair_agrees positive bounded checked).2.2 layout alive input
    exact ⟨stop, words, carry, by
      simpa only [Go.lower_canonical] using lowering_packed_value positive bounded layout alive⟩

-- Compute rendered sizes a line at a time, rather than reducing a large
-- concatenated byte array in the kernel.
private def intercalatedSize (sep : String) : List String → Nat
  | [] => 0
  | [s] => s.utf8ByteSize
  | s :: t :: ts => s.utf8ByteSize + sep.utf8ByteSize + intercalatedSize sep (t :: ts)

private theorem intercalatedSize_eq (sep : String) (ss : List String) :
    (sep.intercalate ss).utf8ByteSize = intercalatedSize sep ss := by
  induction ss with
  | nil => simp [intercalatedSize]
  | cons s ss ih =>
    cases ss with
    | nil => simp [intercalatedSize]
    | cons t ts => simp only [String.intercalate_cons_cons, String.utf8ByteSize_append, ih,
        intercalatedSize]

private theorem distinctSizes : (widths.map fun n => (canonicalGo n).size).Nodup := by
  simp only [widths, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
    canonicalGo, Go.render, String.toUTF8_eq_toByteArray, String.size_toByteArray, intercalatedSize_eq]
  -- Reduce the 32 sizes once before checking the finite Nodup claim.
  conv =>
    arg 1
    cbv
  decide

private theorem width_eq_of_canonicalGo_eq {m n : Nat}
    (hm : m ∈ widths) (hn : n ∈ widths) (h : canonicalGo m = canonicalGo n) : m = n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hm
  obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hn
  have hij : i = j := distinctSizes.eq_of_getElem_eq (by simpa [widths] using hi)
    (by simpa [widths] using hj) (by simpa [widths, List.getElem_range'] using congrArg ByteArray.size h)
  rw [hij]

/-- Canonical source files are recognized at their own width, regardless of search order. -/
theorem recognizeGo_complete {n : Nat} (positive : 1 ≤ n) (bounded : n ≤ 32) :
    recognizeGo (canonicalGo n) = some n := by
  have hn := (mem_widths n).mpr ⟨positive, bounded⟩
  cases h : recognizeGo (canonicalGo n) with
  | none =>
    exact False.elim (List.find?_eq_none.mp h n hn (decide_eq_true rfl))
  | some m =>
    obtain ⟨positive', bounded', he⟩ := recognizeGo_sound h
    rw [width_eq_of_canonicalGo_eq hn ((mem_widths m).mpr ⟨positive', bounded'⟩) he]

/-- Every in-range canonical Go source compiles to the exact rendering of its lowering. -/
theorem compileGo_complete {n : Nat} (positive : 1 ≤ n) (bounded : n ≤ 32) :
    compileGo (canonicalGo n) = some (render (Go.lower (Go.canonical n))).toUTF8 := by
  simp [compileGo, recognizeGo_complete positive bounded]

end PtxProof
