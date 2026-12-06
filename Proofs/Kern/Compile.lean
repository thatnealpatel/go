import Proofs.Kern.Render
import Proofs.Kern.Preserve
import Proofs.Kern.Ast.VecAdd
import Proofs.Kern.Ast.MulCols
import Proofs.Kern.Ast.Carry
import Proofs.Kern.Ast.MontMul
import Proofs.Kern.Ast.MontExp
import Proofs.Kern.Ast.MillerRabin
import Proofs.Kern.Ast.MontPow

/-! The kernel compiler by name: exact canonical Go bytes in, the rendering
of the lowered kernel out. No Go text is parsed: a source is accepted only
when it equals the Go spelling of a registered syntax tree byte for byte. -/
namespace Kern

/-- The kernels the compiler knows, by Go function name. -/
def registry : List Kernel :=
  [Ast.VecAdd.kernel, Ast.MulCols.kernel, Ast.Carry.kernel, Ast.MontMul.kernel,
   Ast.MontExp.kernel, Ast.MillerRabin.kernel, Ast.MontPow.kernel]

def lookup (name : String) : Option Kernel := registry.find? (·.name == name)

/-- Exact bytes of a kernel's Go source. -/
def canonicalGo (k : Kernel) : ByteArray := k.go.toUTF8

/-- Exact bytes of a kernel's PTX: the rendering of its lowering. -/
def canonicalPtx (k : Kernel) : ByteArray := k.ptx.toUTF8

/-- Compile kernel `name`: succeed only on the exact canonical source of the
    registered kernel of that name, with the rendering of its lowering. -/
def compileKern (name : String) (source : ByteArray) : Option ByteArray :=
  match lookup name with
  | some k => if source.data = (canonicalGo k).data then some (canonicalPtx k) else none
  | none => none

/-- Exact-pair check for artifact tooling: `ptx` and `go` are the canonical
    PTX and Go bytes of the registered kernel `name`. -/
def matchesKernPair (name : String) (ptx go : ByteArray) : Bool :=
  match lookup name with
  | some k => decide (ptx.data = (canonicalPtx k).data) && decide (go.data = (canonicalGo k).data)
  | none => false

/-- The PTX half of `matchesKernPair`. -/
def matchesKernPtx (name : String) (ptx : ByteArray) : Bool :=
  match lookup name with
  | some k => decide (ptx.data = (canonicalPtx k).data)
  | none => false

/-- Registered kernels have distinct names. -/
theorem registry_names : (registry.map (·.name)).Nodup := by decide

/-- Registered kernels refer only to their declared variables and buffers. -/
theorem registry_wf : ∀ k ∈ registry, k.wf = true := by decide

theorem lookup_sound {name : String} {k : Kernel} (h : lookup name = some k) :
    k ∈ registry ∧ k.name = name :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private theorem find_name {l : List Kernel} (hn : (l.map (·.name)).Nodup) {k : Kernel}
    (hk : k ∈ l) : l.find? (·.name == k.name) = some k := by
  induction l with
  | nil => cases hk
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hk with rfl | hk
    · simp
    · have hne : a.name ≠ k.name := fun e => hn.1 (e ▸ List.mem_map_of_mem hk)
      simp [hne, ih hn.2 hk]

theorem lookup_complete {k : Kernel} (hk : k ∈ registry) : lookup k.name = some k :=
  find_name registry_names hk

/-- **Soundness of the byte compiler.** Every successful compilation
    identifies the registered kernel of the requested name; the source is
    exactly its Go spelling, the target is exactly the rendering of its
    lowering, and that lowering preserves the meaning of the kernel body
    for one thread (`Kernel.preserved`). -/
theorem compileKern_sound {name : String} {source target : ByteArray}
    (compiled : compileKern name source = some target) :
    ∃ k, k ∈ registry ∧ k.name = name ∧ k.wf = true ∧ source = canonicalGo k ∧
      target = canonicalPtx k ∧
      ∀ {cfg : Ptx.Config} {env : BufEnv} {t : Ptx.Thread} {m : Memory} {tr : Trace}
        {σ' : State},
        (∀ b, b < k.bufs.length → cfg.param64 b = env.base b) → t.pc = 0 → t.halted = false →
        Runs env k.body (k.entry cfg t m) tr σ' →
        ∃ t', (Ptx.system (lowerKernel k) cfg).Reaches t m tr t' σ'.mem ∧ t'.halted = true ∧
          (∀ v, t'.r32 (.var v) = σ'.v32 v) ∧ (∀ v, t'.r64 (.var v) = σ'.v64 v) := by
  unfold compileKern at compiled
  cases h : lookup name with
  | none => simp [h] at compiled
  | some k =>
    rw [h] at compiled
    replace compiled : (if source.data = (canonicalGo k).data then some (canonicalPtx k)
      else none) = some target := compiled
    obtain ⟨hk, hname⟩ := lookup_sound h
    by_cases hs : source.data = (canonicalGo k).data
    · simp only [hs, ↓reduceIte, Option.some.injEq] at compiled
      exact ⟨k, hk, hname, registry_wf k hk, ByteArray.ext hs, compiled.symm,
        fun hbase hpc hlive run => k.preserved (registry_wf k hk) hbase hpc hlive run⟩
    · simp [hs] at compiled

/-- **Completeness of the byte compiler.** The Go spelling of every
    registered kernel compiles, under that kernel's name, to the rendering
    of its lowering. -/
theorem compileKern_complete {k : Kernel} (hk : k ∈ registry) :
    compileKern k.name (canonicalGo k) = some (canonicalPtx k) := by
  simp [compileKern, lookup_complete hk]

/-- The pair check accepts exactly the compiler's input/output pairs. -/
theorem matchesKernPair_iff (name : String) (ptx go : ByteArray) :
    matchesKernPair name ptx go = true ↔ compileKern name go = some ptx := by
  unfold matchesKernPair compileKern
  cases lookup name with
  | none => simp
  | some k =>
    by_cases hs : go.data = (canonicalGo k).data
    · simp only [hs, decide_true, Bool.and_true, decide_eq_true_eq, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => (ByteArray.ext h).symm, fun h => by rw [← h]⟩
    · simp [hs]

/-- A checked pair is a compiler input/output pair, so everything
    `compileKern_sound` states holds of it. -/
theorem checked_kern_pair {name : String} {ptx go : ByteArray}
    (checked : matchesKernPair name ptx go = true) : compileKern name go = some ptx :=
  (matchesKernPair_iff name ptx go).mp checked

end Kern
