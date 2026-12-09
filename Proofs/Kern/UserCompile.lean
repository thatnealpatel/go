import Proofs.Kern.UserParse
import Proofs.Kern.Render
import Proofs.Kern.Preserve

/-! The user kernel path of `gompile-verified`. Parsing alone does not
    authorize code generation: the tree must spell the original bytes. -/
namespace Kern.User

private def checked (name : String) (source : ByteArray) (k : Kernel) : Except String ByteArray :=
  if k.name = name ∧ k.wf = true ∧ source = k.go.toUTF8 then
    .ok k.userPtx.toUTF8
  else .error "expected the canonical spelling of a well-formed kernel"

/-- Compile a named kernel from its source file, with no registry lookup. -/
def compile (name : String) (source : ByteArray) : Except String ByteArray :=
  match String.fromUTF8? source with
  | none => .error "source is not UTF-8"
  | some text => match parse name text with
    | .error e => .error e
    | .ok k => checked name source k

/-- Every success identifies a tree whose canonical Go is the exact input,
    whose rendered lowering is the exact output, and whose terminating,
    in-bounds source runs are preserved in the PTX model. This does not
    assert that an arbitrary launch meets the bounds or non-interference
    conditions, or that external Go and PTX implementations agree with the models. -/
theorem compile_sound {name : String} {source target : ByteArray}
    (compiled : compile name source = .ok target) :
    ∃ k : Kernel, k.name = name ∧ k.wf = true ∧ source = k.go.toUTF8 ∧ target = k.userPtx.toUTF8 ∧
      ∀ {cfg : Ptx.Config} {env : BufEnv} {t : Ptx.Thread} {m : Memory} {tr : Trace} {σ' : State},
        (∀ b, b < k.bufs.length → cfg.param64 b = env.base b) → t.pc = 0 → t.halted = false →
        Runs env k.body (k.entry cfg t m) tr σ' →
        ∃ t', (Ptx.system (lowerKernel k) cfg).Reaches t m tr t' σ'.mem ∧ t'.halted = true ∧
          (∀ v, t'.r32 (.var v) = σ'.v32 v) ∧ (∀ v, t'.r64 (.var v) = σ'.v64 v) := by
  unfold compile at compiled
  split at compiled <;> try contradiction
  split at compiled <;> try contradiction
  unfold checked at compiled
  split at compiled
  · rename_i h
    have ⟨hn, hw, hs⟩ := h
    cases compiled
    exact ⟨_, hn, hw, hs, rfl, fun hb hp hl run => Kernel.preserved _ hw hb hp hl run⟩
  · contradiction

end Kern.User
