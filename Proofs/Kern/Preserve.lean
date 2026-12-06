import Proofs.Kern.Lower

/-! Semantic preservation for one thread.

If a source statement runs from a state without a bounds fault, the PTX
code that `lower` produces for it, placed anywhere in a program whose
labels are defined once, runs from any matching machine state through the
same loads and stores to a matching machine state. `Kernel.preserved`
states this for a whole kernel started at its entry. -/
namespace Kern
open Ptx

/-! ### The source operators are the PTX operators -/

theorem BinOp.ptx_eval (op : BinOp) (a b : BitVec n) : op.ptx.eval a b = op.eval a b := by
  cases op <;> first | rfl | exact (BitVec.mul_def ..).symm

private theorem shl_min (a : BitVec n) (c : Nat) : a <<< min c n = a <<< c := by
  by_cases h : c ≤ n
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h1 : 2^n ∣ a.toNat * 2^n := Nat.dvd_mul_left _ _
    have h2 : 2^n ∣ a.toNat * 2^c := by
      have : c = n + (c - n) := by omega
      rw [this, Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.dvd_mul_right_of_dvd h1 _
    rw [Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd h2]

private theorem shr_min (a : BitVec n) (c : Nat) : a >>> min c n = a >>> c := by
  by_cases h : c ≤ n
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have ha := a.isLt
    have h1 : 2^n ≤ 2^c := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt (by omega)]

/-- PTX clamps the shift amount to the width; Go's shift is already zero
    from the width on. -/
theorem ShiftOp.ptx_eval (op : ShiftOp) (a : BitVec n) (c : U32) :
    op.ptx.eval a c = op.eval a c.toNat := by
  cases op
  · exact shl_min a c.toNat
  · exact shr_min a c.toNat

theorem Cmp.ptx_eval (c : Cmp) (a b : BitVec n) : c.ptx.eval a b = c.eval a b := by
  cases c <;> rfl

/-- `cvt.u64.u32`, `shl.b64` by 2 and `add.u64` compute the element address. -/
private theorem addr_var (base : U64) (x : U32) :
    (x.setWidth 64 <<< min (2 : U32).toNat 64) + base = base + BitVec.ofNat 64 (4 * x.toNat) := by
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  have h2 : min (2 : U32).toNat 64 = 2 := rfl
  rw [h2, Nat.mod_eq_of_lt (show x.toNat < 2^64 by omega)]
  omega

/-! ### Labels -/

/-- The labels a program defines, in order. -/
def labels : List Instr → List Nat
  | [] => []
  | .label l :: rest => l :: labels rest
  | _ :: rest => labels rest

theorem labels_append (a b : List Instr) : labels (a ++ b) = labels a ++ labels b := by
  induction a with
  | nil => rfl
  | cons i a ih => cases i <;> simp [labels, ih]

private theorem findLabel_append {pre post : List Instr} {l : Nat} (h : l ∉ labels pre) :
    findLabel (pre ++ .label l :: post) l = some pre.length := by
  induction pre with
  | nil => simp [findLabel]
  | cons i pre ih =>
    cases i with
    | label l' =>
      have hne : l' ≠ l := fun e => h (by simp [labels, e])
      have := ih (fun hm => h (by simp [labels, hm]))
      simp [findLabel, hne, this]
    | _ =>
      have := ih (fun hm => h (by simpa [labels] using hm))
      simp [findLabel, this]

/-- In a program that defines each label once, a branch finds the definition. -/
theorem findLabel_unique {code pre post : List Instr} {l : Nat} (hu : (labels code).Nodup)
    (hc : code = pre ++ .label l :: post) : findLabel code l = some pre.length := by
  subst hc
  rw [labels_append] at hu
  have hd := (List.nodup_append.mp hu).2.2
  exact findLabel_append (fun hm => hd l hm l (by simp [labels]) rfl)

/-! ### Matching states -/

/-- The thread holds the source variables in its `var` registers and the
    buffer bases in its `buf` registers, and has not halted. Temporaries,
    predicates and the program counter are unconstrained. -/
structure Match (env : BufEnv) (nb : Nat) (σ : State) (t : Thread) : Prop where
  v32 : ∀ v, t.r32 (.var v) = σ.v32 v
  v64 : ∀ v, t.r64 (.var v) = σ.v64 v
  base : ∀ b, b < nb → t.r64 (.buf b) = env.base b
  live : t.halted = false

namespace Match
variable {env : BufEnv} {nb : Nat} {σ : State} {t : Thread}

theorem congr (h : Match env nb σ t) {t' : Thread}
    (h32 : ∀ v, t'.r32 (.var v) = t.r32 (.var v)) (h64 : ∀ v, t'.r64 (.var v) = t.r64 (.var v))
    (hb : ∀ b, t'.r64 (.buf b) = t.r64 (.buf b)) (hl : t'.halted = t.halted) :
    Match env nb σ t' :=
  ⟨fun v => (h32 v).trans (h.v32 v), fun v => (h64 v).trans (h.v64 v),
   fun b hlt => (hb b).trans (h.base b hlt), hl.trans h.live⟩

theorem mem (h : Match env nb σ t) (m : Memory) : Match env nb {σ with mem := m} t :=
  ⟨h.v32, h.v64, h.base, h.live⟩

theorem opd (h : Match env nb σ t) : {w : Width} → (a : Opd w) → a.ptx.eval t = a.eval σ
  | .w32, .var v => h.v32 v
  | .w64, .var v => h.v64 v
  | _, .lit _ => rfl

/-- Assigning a variable on both sides. -/
theorem set (h : Match env nb σ t) (w : Width) (v : Nat) (x : Val w) :
    Match env nb (σ.set w v x) (t.set w (.var v) x).next := by
  cases w
  · refine ⟨fun v' => ?_, h.v64, h.base, h.live⟩
    show update t.r32 (.var v) x (.var v') = update σ.v32 v x v'
    by_cases hv : v' = v
    · subst hv; rw [update_same, update_same]
    · rw [update_other _ _ _ _ hv, update_other _ _ _ _ (by simpa using hv)]; exact h.v32 v'
  · refine ⟨h.v32, fun v' => ?_, fun b hb => ?_, h.live⟩
    · show update t.r64 (.var v) x (.var v') = update σ.v64 v x v'
      by_cases hv : v' = v
      · subst hv; rw [update_same, update_same]
      · rw [update_other _ _ _ _ hv, update_other _ _ _ _ (by simpa using hv)]; exact h.v64 v'
    · show update t.r64 (.var v) x (.buf b) = env.base b
      rw [update_other _ _ _ _ (by simp)]; exact h.base b hb

end Match

/-! ### Single steps -/

namespace Match
variable {env : BufEnv} {nb : Nat} {σ : State} {t : Thread}

theorem next (h : Match env nb σ t) : Match env nb σ t.next := ⟨h.v32, h.v64, h.base, h.live⟩

theorem jump (h : Match env nb σ t) (p : Nat) : Match env nb σ {t with pc := p} :=
  ⟨h.v32, h.v64, h.base, h.live⟩

theorem setPred (h : Match env nb σ t) (q : Nat → Bool) (p : Nat) :
    Match env nb σ {t with pred := q, pc := p} := ⟨h.v32, h.v64, h.base, h.live⟩

theorem tmp32 (h : Match env nb σ t) (x : U32) : Match env nb σ (t.set .w32 .tmp x).next := by
  refine ⟨fun v => ?_, h.v64, h.base, h.live⟩
  show update t.r32 .tmp x (.var v) = σ.v32 v
  rw [update_other _ _ _ _ (by simp)]; exact h.v32 v

theorem tmp64 (h : Match env nb σ t) (x : U64) : Match env nb σ (t.set .w64 .tmp x).next := by
  refine ⟨h.v32, fun v => ?_, fun b hb => ?_, h.live⟩
  · show update t.r64 .tmp x (.var v) = σ.v64 v
    rw [update_other _ _ _ _ (by simp)]; exact h.v64 v
  · show update t.r64 .tmp x (.buf b) = env.base b
    rw [update_other _ _ _ _ (by simp)]; exact h.base b hb

end Match

/-- Proves `code = pre ++ ins :: post` (or `pre ++ c ++ post`) for a given
    `pre` from a layout of `code`, choosing the rest. -/
local macro "layout" h:ident : tactic =>
  `(tactic| (refine Eq.trans $h:ident ?_; first
      | rfl
      | (simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
      | simp only [List.append_assoc, List.cons_append, List.nil_append]))

/-- Program-counter arithmetic. -/
local macro "len" : tactic =>
  `(tactic| first
      | omega
      | (simp only [lower, List.length_append, List.length_cons, List.length_nil,
          Thread.next_pc, Thread.set_pc] at * <;> omega))

section Steps
variable {code : List Instr} {cfg : Config} {env : BufEnv} {nb : Nat}

private theorem fetch {pre post : List Instr} {ins : Instr} (hc : code = pre ++ ins :: post)
    {t : Thread} (hpc : t.pc = pre.length) (hl : t.halted = false) :
    (system code cfg).act t = Instr.act code cfg t ins := by
  subst hc; simp [system, act, hl, hpc]

/-- One internal step of the instruction at `pre.length`. -/
private theorem step1 {pre post : List Instr} {ins : Instr} {t t' : Thread}
    (hc : code = pre ++ ins :: post) (hpc : t.pc = pre.length) (hl : t.halted = false)
    (hact : Instr.act code cfg t ins = some (.internal t')) (m : Memory) :
    (system code cfg).Reaches t m [] t' m :=
  .internal ((fetch hc hpc hl).trans hact) m

/-- An instruction that assigns a variable. -/
private theorem set_step {pre post : List Instr} {ins : Instr} {σ : State} {t : Thread}
    {w : Width} {v : Nat} {x : Val w}
    (hc : code = pre ++ ins :: post) (hm : Match env nb σ t) (hpc : t.pc = pre.length)
    (hact : Instr.act code cfg t ins = some (.internal (t.set w (.var v) x).next)) :
    ∃ t', (system code cfg).Reaches t σ.mem [] t' (σ.set w v x).mem ∧
      Match env nb (σ.set w v x) t' ∧ t'.pc = pre.length + 1 := by
  refine ⟨_, ?_, hm.set w v x, by simp [hpc]⟩
  rw [State.set_mem]; exact step1 hc hpc hm.live hact _

/-- An instruction that assigns the u32 temporary. -/
private theorem tmp32_step {pre post : List Instr} {ins : Instr} {σ : State} {t : Thread}
    {x : U32} (hc : code = pre ++ ins :: post) (hm : Match env nb σ t) (hpc : t.pc = pre.length)
    (hact : Instr.act code cfg t ins = some (.internal (t.set .w32 .tmp x).next)) (m : Memory) :
    ∃ t', (system code cfg).Reaches t m [] t' m ∧ Match env nb σ t' ∧
      t'.pc = pre.length + 1 ∧ t'.r32 .tmp = x ∧ t'.r64 = t.r64 :=
  ⟨_, step1 hc hpc hm.live hact m, hm.tmp32 x, by simp [hpc], by simp, rfl⟩

/-- An instruction that assigns the u64 temporary. -/
private theorem tmp64_step {pre post : List Instr} {ins : Instr} {σ : State} {t : Thread}
    {x : U64} (hc : code = pre ++ ins :: post) (hm : Match env nb σ t) (hpc : t.pc = pre.length)
    (hact : Instr.act code cfg t ins = some (.internal (t.set .w64 .tmp x).next)) (m : Memory) :
    ∃ t', (system code cfg).Reaches t m [] t' m ∧ Match env nb σ t' ∧
      t'.pc = pre.length + 1 ∧ t'.r64 .tmp = x :=
  ⟨_, step1 hc hpc hm.live hact m, hm.tmp64 x, by simp [hpc], by simp⟩

private theorem label_step {pre post : List Instr} {l : Nat} {σ : State} {t : Thread}
    (hc : code = pre ++ .label l :: post) (hm : Match env nb σ t) (hpc : t.pc = pre.length)
    (m : Memory) :
    ∃ t', (system code cfg).Reaches t m [] t' m ∧ Match env nb σ t' ∧ t'.pc = pre.length + 1 :=
  ⟨t.next, step1 hc hpc hm.live (by rfl) m, hm.next, by simp [hpc]⟩

private theorem bra_step {pre post : List Instr} {l p : Nat} {σ : State} {t : Thread}
    (hc : code = pre ++ .bra l :: post) (hm : Match env nb σ t) (hpc : t.pc = pre.length)
    (hl : findLabel code l = some p) (m : Memory) :
    ∃ t', (system code cfg).Reaches t m [] t' m ∧ Match env nb σ t' ∧ t'.pc = p :=
  ⟨{t with pc := p}, step1 hc hpc hm.live (by simp [Instr.act, hl]) m, hm.jump p, rfl⟩

/-- `setp` then a guarded branch: fall through when the comparison differs
    from the guard's sense, jump to the label's definition otherwise. -/
private theorem cond_steps {pre post : List Instr} {w : Width} {c : Cmp} {a b : Opd w}
    {sense : Bool} {l : Nat} {σ : State} {t : Thread}
    (hc : code = pre ++ .setp w c.ptx 0 a.ptx b.ptx :: .braIf 0 sense l :: post)
    (hm : Match env nb σ t) (hpc : t.pc = pre.length) (m : Memory) :
    (c.eval (a.eval σ) (b.eval σ) ≠ sense →
      ∃ t', (system code cfg).Reaches t m [] t' m ∧ Match env nb σ t' ∧ t'.pc = pre.length + 2) ∧
    (c.eval (a.eval σ) (b.eval σ) = sense → ∀ p, findLabel code l = some p →
      ∃ t', (system code cfg).Reaches t m [] t' m ∧ Match env nb σ t' ∧ t'.pc = p) := by
  have hc₁ : code = (pre ++ [.setp w c.ptx 0 a.ptx b.ptx]) ++ .braIf 0 sense l :: post := by
    simp [hc]
  generalize hq : c.eval (a.eval σ) (b.eval σ) = q
  have h₁ : (system code cfg).Reaches t m []
      {t with pred := update t.pred 0 q, pc := t.pc + 1} m :=
    step1 hc hpc hm.live (by simp only [Instr.act, hm.opd, Cmp.ptx_eval, hq]) m
  have hm₁ : Match env nb σ {t with pred := update t.pred 0 q, pc := t.pc + 1} :=
    hm.setPred _ _
  have hpc₁ : ({t with pred := update t.pred 0 q, pc := t.pc + 1} : Thread).pc =
      (pre ++ [Instr.setp w c.ptx 0 a.ptx b.ptx]).length := by simp [hpc]
  constructor
  · intro hne
    exact ⟨_, h₁.trans (step1 hc₁ hpc₁ hm₁.live (by simp [Instr.act, hne]) m), hm₁.next,
      by simp [hpc]⟩
  · intro heq p hl
    exact ⟨_, h₁.trans (step1 hc₁ hpc₁ hm₁.live (by simp [Instr.act, heq, hl]) m), hm₁.jump p,
      rfl⟩

private theorem pad_cases (e : Bool) (c : List Instr) : pad e c = [] ∨ pad e c = [nop] := by
  unfold pad
  split
  · exact .inr rfl
  · exact .inl rfl
  · cases e <;> simp

private theorem pad_steps {pre post : List Instr} (e : Bool) (c : List Instr) {σ : State}
    {t : Thread} (hc : code = pre ++ pad e c ++ post) (hm : Match env nb σ t)
    (hpc : t.pc = pre.length) (m : Memory) :
    ∃ t', (system code cfg).Reaches t m [] t' m ∧ Match env nb σ t' ∧
      t'.pc = pre.length + (pad e c).length := by
  rcases pad_cases e c with h | h
  · exact ⟨t, .refl, hm, by simp [h, hpc]⟩
  · rw [h] at hc ⊢
    exact ⟨(t.set .w32 .tmp 0).next,
      step1 (show code = pre ++ nop :: post by simpa using hc) hpc hm.live (by rfl) m, hm.tmp32 0,
      by simp [hpc]⟩

/-- The address code leaves the element's address in the u64 temporary. -/
private theorem addr_steps {pre post : List Instr} {b : Nat} (i : Opd .w32) {σ : State}
    {t : Thread} (hc : code = pre ++ addrCode b i ++ post) (hm : Match env nb σ t)
    (hb : b < nb) (hpc : t.pc = pre.length) (m : Memory) :
    ∃ t', (system code cfg).Reaches t m [] t' m ∧ Match env nb σ t' ∧
      t'.pc = pre.length + (addrCode b i).length ∧ t'.r64 .tmp = env.addr b (i.eval σ) := by
  cases i with
  | var v =>
    have h₀ : code = pre ++ .zext .tmp (.var v) :: .shift .w64 .shl .tmp (.reg .tmp) (.imm 2) ::
        .arith .w64 .add .tmp (.reg .tmp) (.reg (.buf b)) :: post := by simpa [addrCode] using hc
    obtain ⟨t₁, hr₁, hm₁, hpc₁, hx₁⟩ := tmp64_step (code := code) (cfg := cfg)
      (x := (t.r32 (.var v)).setWidth 64) h₀ hm hpc (by rfl) m
    obtain ⟨t₂, hr₂, hm₂, hpc₂, hx₂⟩ := tmp64_step (code := code) (cfg := cfg)
      (x := Shift.shl.eval (t₁.r64 .tmp) (2 : U32)) (pre := pre ++ [.zext .tmp (.var v)])
      (by layout h₀) hm₁ (by len) (by rfl) m
    obtain ⟨t₃, hr₃, hm₃, hpc₃, hx₃⟩ := tmp64_step (code := code) (cfg := cfg)
      (x := t₂.r64 .tmp + t₂.r64 (.buf b))
      (pre := pre ++ [.zext .tmp (.var v), .shift .w64 .shl .tmp (.reg .tmp) (.imm 2)])
      (by layout h₀) hm₂ (by len) (by rfl) m
    refine ⟨t₃, (hr₁.trans hr₂).trans hr₃, hm₃, by simp only [addrCode]; len, ?_⟩
    rw [hx₃, hx₂, hx₁, hm₂.base b hb, hm.v32 v]
    exact addr_var _ _
  | lit x =>
    have h₀ : code = pre ++ .arith .w64 .add .tmp (.reg (.buf b))
        (.imm (BitVec.ofNat 64 (4 * x.toNat))) :: post := by simpa [addrCode] using hc
    obtain ⟨t₁, hr₁, hm₁, hpc₁, hx₁⟩ := tmp64_step (code := code) (cfg := cfg)
      (x := t.r64 (.buf b) + BitVec.ofNat 64 (4 * x.toNat)) h₀ hm hpc (by rfl) m
    exact ⟨t₁, hr₁, hm₁, by simp only [addrCode]; len, by rw [hx₁, hm.base b hb]; rfl⟩

private theorem load_step {pre post : List Instr} {v : Nat} {t : Thread}
    (hc : code = pre ++ .load (.var v) .tmp :: post) (hpc : t.pc = pre.length)
    (hl : t.halted = false) (m : Memory) :
    (system code cfg).Reaches t m [.read (t.r64 .tmp)]
      (t.set .w32 (.var v) (m (t.r64 .tmp))).next m :=
  System.Reaches.load (k := fun x => (t.set .w32 (.var v) x).next)
    ((fetch hc hpc hl).trans rfl) m

private theorem store_step {pre post : List Instr} {src : Reg} {t : Thread}
    (hc : code = pre ++ .store .tmp src :: post) (hpc : t.pc = pre.length)
    (hl : t.halted = false) (m : Memory) :
    (system code cfg).Reaches t m [.write (t.r64 .tmp)] t.next
      (update m (t.r64 .tmp) (t.r32 src)) :=
  System.Reaches.store ((fetch hc hpc hl).trans rfl) m

end Steps

/-! ### Statements -/

section Sim
variable (code : List Instr) (cfg : Config) (env : BufEnv) (n32 n64 nb : Nat)

/-- A statement's code, anywhere in `code`, follows a terminating run of
    the statement from a matching state. -/
def SimRun (s : Stmt) (σ : State) (tr : Trace) (σ' : State) : Prop :=
  s.inRange n32 n64 nb = true → ∀ (n : Nat) (pre post : List Instr) (t : Thread),
    code = pre ++ (lower s n).1 ++ post → Match env nb σ t → t.pc = pre.length →
    ∃ t', (system code cfg).Reaches t σ.mem tr t' σ'.mem ∧ Match env nb σ' t' ∧
      t'.pc = pre.length + (lower s n).1.length

/-- The same for a loop continuing from its test, where the thread is at
    the test's label. -/
def SimIter (i : Nat) (a b : Opd .w32) (body : Stmt) (σ : State) (tr : Trace) (σ' : State) :
    Prop :=
  (Stmt.loop i a b body).inRange n32 n64 nb = true →
  ∀ (n : Nat) (pre post : List Instr) (t : Thread),
    code = pre ++ (lower (.loop i a b body) n).1 ++ post → Match env nb σ t →
    t.pc = pre.length + (lower body (n+2)).1.length + 4 →
    ∃ t', (system code cfg).Reaches t σ.mem tr t' σ'.mem ∧ Match env nb σ' t' ∧
      t'.pc = pre.length + (lower (.loop i a b body) n).1.length

def Sim : Phase → Stmt → State → Trace → State → Prop
  | .run, s, σ, tr, σ' => SimRun code cfg env n32 n64 nb s σ tr σ'
  | .iter, .loop i a b body, σ, tr, σ' => SimIter code cfg env n32 n64 nb i a b body σ tr σ'
  | .iter, _, _, _, _ => True

variable {code cfg env n32 n64 nb}

private theorem one {pre post : List Instr} {ins : Instr} (hc : code = pre ++ [ins] ++ post) :
    code = pre ++ ins :: post := by simpa using hc

/-- Layout of a loop's code. -/
private theorem loop_layout {pre post : List Instr} {i : Nat} {a b : Opd .w32} {body : Stmt}
    {n : Nat} (hc : code = pre ++ (lower (.loop i a b body) n).1 ++ post) :
    code = pre ++ .mov .w32 (.var i) a.ptx :: .bra (n+1) :: .label n :: ((lower body (n+2)).1 ++
      .arith .w32 .add (.var i) (.reg (.var i)) (.imm 1) :: .label (n+1) ::
      .setp .w32 (Cmp.ptx .lt) 0 (Opd.ptx (.var i)) b.ptx :: .braIf 0 true n :: post) := by
  simpa [lower, Cmp.ptx, Opd.ptx] using hc

theorem sim (hu : (labels code).Nodup) {ph : Phase} {s : Stmt} {σ : State} {tr : Trace}
    {σ' : State} (h : Exec env ph s σ tr σ') : Sim code cfg env n32 n64 nb ph s σ tr σ' := by
  induction h with
  | skip =>
    intro _ n pre post th hc hm hpc
    exact ⟨th, .refl, hm, by simp [lower, hpc]⟩
  | @seq s t σ σ₁ σ₂ tr₁ tr₂ _ _ ih₁ ih₂ =>
    intro wf n pre post th hc hm hpc
    simp only [Stmt.inRange, Bool.and_eq_true] at wf
    have hc : code = pre ++ ((lower s n).1 ++ (lower t (lower s n).2).1) ++ post := hc
    obtain ⟨t₁, hr₁, hm₁, hpc₁⟩ := ih₁ wf.1 n pre ((lower t (lower s n).2).1 ++ post) th
      (by simpa using hc) hm hpc
    obtain ⟨t₂, hr₂, hm₂, hpc₂⟩ := ih₂ wf.2 (lower s n).2 (pre ++ (lower s n).1) post t₁
      (by simpa using hc) hm₁ (by len)
    exact ⟨t₂, hr₁.trans hr₂, hm₂, by len⟩
  | @decl w v x σ =>
    intro _ n pre post th hc hm hpc
    exact set_step (one hc) hm hpc (by rfl)
  | @assign w v a σ =>
    intro _ n pre post th hc hm hpc
    exact set_step (one hc) hm hpc (by simp only [Instr.act, hm.opd])
  | @bin w v op a b σ =>
    intro _ n pre post th hc hm hpc
    exact set_step (one hc) hm hpc (by simp only [Instr.act, hm.opd, BinOp.ptx_eval])
  | @shift w v op a c σ =>
    intro _ n pre post th hc hm hpc
    exact set_step (one hc) hm hpc
      (by simp only [Instr.act, hm.opd, ShiftOp.ptx_eval, Operand.eval_imm])
  | @widen v a σ =>
    intro _ n pre post th hc hm hpc
    cases a with
    | var x =>
      exact set_step (one hc) hm hpc (by
        show _ = some (Action.internal (th.set .w64 (.var v) ((σ.v32 x).setWidth 64)).next)
        rw [← hm.v32 x]; rfl)
    | lit x => exact set_step (one hc) hm hpc (by rfl)
  | @narrow v a σ =>
    intro _ n pre post th hc hm hpc
    cases a with
    | var x =>
      exact set_step (one hc) hm hpc (by
        show _ = some (Action.internal (th.set .w32 (.var v) ((σ.v64 x).setWidth 32)).next)
        rw [← hm.v64 x]; rfl)
    | lit x => exact set_step (one hc) hm hpc (by rfl)
  | @load v b i σ hi =>
    intro wf n pre post th hc hm hpc
    have hb : b < nb := by
      simp only [Stmt.inRange, Bool.and_eq_true, decide_eq_true_eq] at wf; exact wf.1.2
    have h₀ : code = pre ++ addrCode b i ++ (.load (.var v) .tmp :: post) := by
      simpa [lower] using hc
    obtain ⟨t₁, hr₁, hm₁, hpc₁, ha⟩ := addr_steps (code := code) (cfg := cfg) i h₀ hm hb hpc σ.mem
    have hr₂ := load_step (code := code) (cfg := cfg) (v := v) (t := t₁) (pre := pre ++ addrCode b i)
      (by layout h₀) (by len) hm₁.live σ.mem
    rw [ha] at hr₂
    exact ⟨_, hr₁.trans hr₂, hm₁.set .w32 v _, by len⟩
  | @store b i a σ hi =>
    intro wf n pre post th hc hm hpc
    have hb : b < nb := by
      simp only [Stmt.inRange, Bool.and_eq_true, decide_eq_true_eq] at wf; exact wf.1.1
    cases a with
    | var x =>
      have h₀ : code = pre ++ addrCode b i ++ (.store .tmp (.var x) :: post) := by
        simpa [lower] using hc
      obtain ⟨t₁, hr₁, hm₁, hpc₁, ha⟩ :=
        addr_steps (code := code) (cfg := cfg) i h₀ hm hb hpc σ.mem
      have hr₂ := store_step (code := code) (cfg := cfg) (src := .var x) (t := t₁)
        (pre := pre ++ addrCode b i) (by layout h₀) (by len) hm₁.live σ.mem
      rw [ha, hm₁.v32 x] at hr₂
      exact ⟨t₁.next, hr₁.trans hr₂, (hm₁.mem _).next, by len⟩
    | lit x =>
      have h₀ : code = pre ++ addrCode b i ++
          (.mov .w32 .tmp (.imm x) :: .store .tmp .tmp :: post) := by simpa [lower] using hc
      obtain ⟨t₁, hr₁, hm₁, hpc₁, ha⟩ :=
        addr_steps (code := code) (cfg := cfg) i h₀ hm hb hpc σ.mem
      obtain ⟨t₂, hr₂, hm₂, hpc₂, hx, h64⟩ := tmp32_step (code := code) (cfg := cfg) (x := x)
        (pre := pre ++ addrCode b i) (by layout h₀) hm₁ (by len) (by rfl) σ.mem
      have hr₃ := store_step (code := code) (cfg := cfg) (src := .tmp) (t := t₂)
        (pre := pre ++ addrCode b i ++ [.mov .w32 .tmp (.imm x)]) (by layout h₀) (by len)
        hm₂.live σ.mem
      rw [h64, ha, hx] at hr₃
      exact ⟨t₂.next, (hr₁.trans hr₂).trans hr₃, (hm₂.mem _).next, by len⟩
  | @ifTrue w c a b s σ tr σ' hcnd _ ih =>
    intro wf n pre post th hc hm hpc
    have wf' : s.inRange n32 n64 nb = true := by
      simp only [Stmt.inRange, Bool.and_eq_true] at wf; exact wf.2
    have h₀ : code = pre ++ .setp w c.ptx 0 a.ptx b.ptx :: .braIf 0 false n ::
        ((lower s (n+1)).1 ++ (pad false (lower s (n+1)).1 ++ .label n :: post)) := by
      simpa [lower] using hc
    obtain ⟨t₁, hr₁, hm₁, hpc₁⟩ :=
      (cond_steps (code := code) (cfg := cfg) h₀ hm hpc σ.mem).1 (by simp [hcnd])
    obtain ⟨t₂, hr₂, hm₂, hpc₂⟩ := ih wf' (n+1)
      (pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n])
      (pad false (lower s (n+1)).1 ++ .label n :: post) t₁ (by simpa using h₀) hm₁ (by len)
    obtain ⟨t₃, hr₃, hm₃, hpc₃⟩ := pad_steps (code := code) (cfg := cfg) false (lower s (n+1)).1
      (pre := pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+1)).1)
      (post := .label n :: post) (by simpa using h₀) hm₂ (by len) σ'.mem
    obtain ⟨t₄, hr₄, hm₄, hpc₄⟩ := label_step (code := code) (cfg := cfg) (l := n)
      (pre := pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+1)).1 ++
        pad false (lower s (n+1)).1) (by layout h₀) hm₃ (by len) σ'.mem
    exact ⟨t₄, by simpa using ((hr₁.trans hr₂).trans hr₃).trans hr₄, hm₄, by len⟩
  | @ifFalse w c a b s σ hcnd =>
    intro wf n pre post th hc hm hpc
    have h₀ : code = pre ++ .setp w c.ptx 0 a.ptx b.ptx :: .braIf 0 false n ::
        ((lower s (n+1)).1 ++ (pad false (lower s (n+1)).1 ++ .label n :: post)) := by
      simpa [lower] using hc
    have hl := findLabel_unique hu (l := n)
      (pre := pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+1)).1 ++
        pad false (lower s (n+1)).1) (by layout h₀)
    obtain ⟨t₁, hr₁, hm₁, hpc₁⟩ :=
      (cond_steps (code := code) (cfg := cfg) h₀ hm hpc σ.mem).2 hcnd _ hl
    obtain ⟨t₂, hr₂, hm₂, hpc₂⟩ := label_step (code := code) (cfg := cfg) (l := n)
      (pre := pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+1)).1 ++
        pad false (lower s (n+1)).1) (by layout h₀) hm₁ hpc₁ σ.mem
    exact ⟨t₂, hr₁.trans hr₂, hm₂, by len⟩
  | @elseTrue w c a b s e σ tr σ' hcnd _ ih =>
    intro wf n pre post th hc hm hpc
    have wf' : s.inRange n32 n64 nb = true := by
      simp only [Stmt.inRange, Bool.and_eq_true] at wf; exact wf.1.2
    have h₀ : code = pre ++ .setp w c.ptx 0 a.ptx b.ptx :: .braIf 0 false n ::
        ((lower s (n+2)).1 ++ .bra (n+1) :: .label n :: ((lower e (lower s (n+2)).2).1 ++
          (pad true (lower e (lower s (n+2)).2).1 ++ .label (n+1) :: post))) := by
      simpa [lower] using hc
    obtain ⟨t₁, hr₁, hm₁, hpc₁⟩ :=
      (cond_steps (code := code) (cfg := cfg) h₀ hm hpc σ.mem).1 (by simp [hcnd])
    obtain ⟨t₂, hr₂, hm₂, hpc₂⟩ := ih wf' (n+2)
      (pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n])
      (.bra (n+1) :: .label n :: ((lower e (lower s (n+2)).2).1 ++
          (pad true (lower e (lower s (n+2)).2).1 ++ .label (n+1) :: post))) t₁
      (by simpa using h₀) hm₁ (by len)
    have hl := findLabel_unique hu (l := n+1)
      (pre := pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+2)).1 ++
        [.bra (n+1), .label n] ++ (lower e (lower s (n+2)).2).1 ++
        pad true (lower e (lower s (n+2)).2).1) (by layout h₀)
    obtain ⟨t₃, hr₃, hm₃, hpc₃⟩ := bra_step (code := code) (cfg := cfg)
      (pre := pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+2)).1)
      (by layout h₀) hm₂ (by len) hl σ'.mem
    obtain ⟨t₄, hr₄, hm₄, hpc₄⟩ := label_step (code := code) (cfg := cfg) (l := n+1)
      (pre := pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+2)).1 ++
        [.bra (n+1), .label n] ++ (lower e (lower s (n+2)).2).1 ++
        pad true (lower e (lower s (n+2)).2).1) (by layout h₀) hm₃ hpc₃ σ'.mem
    exact ⟨t₄, by simpa using ((hr₁.trans hr₂).trans hr₃).trans hr₄, hm₄, by len⟩
  | @elseFalse w c a b s e σ tr σ' hcnd _ ih =>
    intro wf n pre post th hc hm hpc
    have wf' : e.inRange n32 n64 nb = true := by
      simp only [Stmt.inRange, Bool.and_eq_true] at wf; exact wf.2
    have h₀ : code = pre ++ .setp w c.ptx 0 a.ptx b.ptx :: .braIf 0 false n ::
        ((lower s (n+2)).1 ++ .bra (n+1) :: .label n :: ((lower e (lower s (n+2)).2).1 ++
          (pad true (lower e (lower s (n+2)).2).1 ++ .label (n+1) :: post))) := by
      simpa [lower] using hc
    have hl := findLabel_unique hu (l := n)
      (pre := pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+2)).1 ++
        [.bra (n+1)]) (by layout h₀)
    obtain ⟨t₁, hr₁, hm₁, hpc₁⟩ :=
      (cond_steps (code := code) (cfg := cfg) h₀ hm hpc σ.mem).2 hcnd _ hl
    obtain ⟨t₂, hr₂, hm₂, hpc₂⟩ := label_step (code := code) (cfg := cfg) (l := n)
      (pre := pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+2)).1 ++
        [.bra (n+1)]) (by layout h₀) hm₁ hpc₁ σ.mem
    obtain ⟨t₃, hr₃, hm₃, hpc₃⟩ := ih wf' (lower s (n+2)).2
      (pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+2)).1 ++
        [.bra (n+1), .label n])
      (pad true (lower e (lower s (n+2)).2).1 ++ .label (n+1) :: post) t₂
      (by simpa using h₀) hm₂ (by len)
    obtain ⟨t₄, hr₄, hm₄, hpc₄⟩ := pad_steps (code := code) (cfg := cfg) true
      (lower e (lower s (n+2)).2).1
      (pre := pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+2)).1 ++
        [.bra (n+1), .label n] ++ (lower e (lower s (n+2)).2).1)
      (post := .label (n+1) :: post) (by simpa using h₀) hm₃ (by len) σ'.mem
    obtain ⟨t₅, hr₅, hm₅, hpc₅⟩ := label_step (code := code) (cfg := cfg) (l := n+1)
      (pre := pre ++ [.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ (lower s (n+2)).1 ++
        [.bra (n+1), .label n] ++ (lower e (lower s (n+2)).2).1 ++
        pad true (lower e (lower s (n+2)).2).1) (by layout h₀) hm₄ (by len) σ'.mem
    exact ⟨t₅, by simpa using (((hr₁.trans hr₂).trans hr₃).trans hr₄).trans hr₅, hm₅, by len⟩
  | @loopInit i a b body σ tr σ' _ ih =>
    intro wf n pre post th hc hm hpc
    have h₀ := loop_layout hc
    obtain ⟨t₁, hr₁, hm₁, hpc₁⟩ := set_step (code := code) (cfg := cfg) (w := .w32) (v := i)
      (x := a.eval σ) h₀ hm hpc (by simp only [Instr.act, hm.opd])
    have hl := findLabel_unique hu (l := n+1)
      (pre := pre ++ [.mov .w32 (.var i) a.ptx, .bra (n+1), .label n] ++ (lower body (n+2)).1 ++
        [.arith .w32 .add (.var i) (.reg (.var i)) (.imm 1)]) (by layout h₀)
    obtain ⟨t₂, hr₂, hm₂, hpc₂⟩ := bra_step (code := code) (cfg := cfg)
      (pre := pre ++ [.mov .w32 (.var i) a.ptx]) (by layout h₀) hm₁ (by len) hl _
    obtain ⟨t₃, hr₃, hm₃, hpc₃⟩ := ih wf n pre post t₂ hc hm₂ (by len)
    exact ⟨t₃, by simpa using (hr₁.trans hr₂).trans hr₃, hm₃, hpc₃⟩
  | @loopDone i a b body σ hcnd =>
    intro wf n pre post th hc hm hpc
    have h₀ := loop_layout hc
    obtain ⟨t₁, hr₁, hm₁, hpc₁⟩ := label_step (code := code) (cfg := cfg) (l := n+1)
      (pre := pre ++ [.mov .w32 (.var i) a.ptx, .bra (n+1), .label n] ++ (lower body (n+2)).1 ++
        [.arith .w32 .add (.var i) (.reg (.var i)) (.imm 1)]) (by layout h₀) hm (by len) σ.mem
    obtain ⟨t₂, hr₂, hm₂, hpc₂⟩ := (cond_steps (code := code) (cfg := cfg) (c := .lt)
      (a := .var i) (b := b) (sense := true) (l := n)
      (pre := pre ++ [.mov .w32 (.var i) a.ptx, .bra (n+1), .label n] ++ (lower body (n+2)).1 ++
        [.arith .w32 .add (.var i) (.reg (.var i)) (.imm 1), .label (n+1)]) (by layout h₀)
      hm₁ (by len) σ.mem).1
      (by show decide ((σ.v32 i).toNat < (b.eval σ).toNat) ≠ true; simpa using hcnd)
    exact ⟨t₂, hr₁.trans hr₂, hm₂, by len⟩
  | @loopStep i a b body σ σ₁ σ₂ tr₁ tr₂ hcnd _ _ ih₁ ih₂ =>
    intro wf n pre post th hc hm hpc
    have wfb : body.inRange n32 n64 nb = true := by
      simp only [Stmt.inRange, Bool.and_eq_true] at wf; exact wf.2
    have h₀ := loop_layout hc
    obtain ⟨t₁, hr₁, hm₁, hpc₁⟩ := label_step (code := code) (cfg := cfg) (l := n+1)
      (pre := pre ++ [.mov .w32 (.var i) a.ptx, .bra (n+1), .label n] ++ (lower body (n+2)).1 ++
        [.arith .w32 .add (.var i) (.reg (.var i)) (.imm 1)]) (by layout h₀) hm (by len) σ.mem
    have hl := findLabel_unique hu (l := n)
      (pre := pre ++ [.mov .w32 (.var i) a.ptx, .bra (n+1)]) (by layout h₀)
    obtain ⟨t₂, hr₂, hm₂, hpc₂⟩ := (cond_steps (code := code) (cfg := cfg) (c := .lt)
      (a := .var i) (b := b) (sense := true) (l := n)
      (pre := pre ++ [.mov .w32 (.var i) a.ptx, .bra (n+1), .label n] ++ (lower body (n+2)).1 ++
        [.arith .w32 .add (.var i) (.reg (.var i)) (.imm 1), .label (n+1)]) (by layout h₀)
      hm₁ (by len) σ.mem).2
      (by show decide ((σ.v32 i).toNat < (b.eval σ).toNat) = true; simpa using hcnd) _ hl
    obtain ⟨t₃, hr₃, hm₃, hpc₃⟩ := label_step (code := code) (cfg := cfg) (l := n)
      (pre := pre ++ [.mov .w32 (.var i) a.ptx, .bra (n+1)]) (by layout h₀) hm₂ hpc₂ σ.mem
    obtain ⟨t₄, hr₄, hm₄, hpc₄⟩ := ih₁ wfb (n+2)
      (pre ++ [.mov .w32 (.var i) a.ptx, .bra (n+1), .label n])
      (.arith .w32 .add (.var i) (.reg (.var i)) (.imm 1) :: .label (n+1) ::
        .setp .w32 (Cmp.ptx .lt) 0 (Opd.ptx (.var i)) b.ptx :: .braIf 0 true n :: post) t₃
      (by simpa using h₀) hm₃ (by len)
    obtain ⟨t₅, hr₅, hm₅, hpc₅⟩ := set_step (code := code) (cfg := cfg) (w := .w32) (v := i)
      (x := σ₁.v32 i + 1)
      (pre := pre ++ [.mov .w32 (.var i) a.ptx, .bra (n+1), .label n] ++ (lower body (n+2)).1)
      (by layout h₀) hm₄ (by len) (by rw [← hm₄.v32 i]; rfl)
    obtain ⟨t₆, hr₆, hm₆, hpc₆⟩ := ih₂ wf n pre post t₅ hc hm₅ (by len)
    exact ⟨t₆, by simpa using ((((hr₁.trans hr₂).trans hr₃).trans hr₄).trans hr₅).trans hr₆,
      hm₆, hpc₆⟩

end Sim

/-! ### Labels of lowered code -/

private theorem labels_pad (e : Bool) (c : List Instr) : labels (pad e c) = [] := by
  rcases pad_cases e c with h | h <;> rw [h] <;> rfl

private theorem labels_addrCode (b : Nat) (i : Opd .w32) : labels (addrCode b i) = [] := by
  cases i <;> rfl

/-- The labels of a statement's code are distinct and lie between the first
    unused label before the statement and the first unused label after it. -/
theorem lower_labels (s : Stmt) : ∀ n, n ≤ (lower s n).2 ∧
    (∀ l ∈ labels (lower s n).1, n ≤ l ∧ l < (lower s n).2) ∧
    (labels (lower s n).1).Nodup := by
  induction s with
  | skip => intro n; simp [lower, labels]
  | seq s t ihs iht =>
    intro n
    obtain ⟨h₁, h₂, h₃⟩ := ihs n
    obtain ⟨h₄, h₅, h₆⟩ := iht (lower s n).2
    have e1 : (lower (.seq s t) n).1 = (lower s n).1 ++ (lower t (lower s n).2).1 := rfl
    have e2 : (lower (.seq s t) n).2 = (lower t (lower s n).2).2 := rfl
    rw [e1, e2, labels_append]
    refine ⟨by omega, fun l hl => ?_, List.nodup_append.mpr ⟨h₃, h₆, fun x hx y hy hxy => ?_⟩⟩
    · rcases List.mem_append.mp hl with hl | hl
      · have := h₂ l hl; omega
      · have := h₅ l hl; omega
    · have := h₂ x hx; have := h₅ y hy; omega
  | decl w v x => intro n; simp [lower, labels]
  | assign w v a => intro n; simp [lower, labels]
  | bin w v op a b => intro n; simp [lower, labels]
  | shift w v op a c => intro n; simp [lower, labels]
  | widen v a => intro n; cases a <;> simp [lower, labels]
  | narrow v a => intro n; cases a <;> simp [lower, labels]
  | load v b i => intro n; simp [lower, labels_append, labels_addrCode, labels]
  | store b i a => intro n; cases a <;> simp [lower, labels_append, labels_addrCode, labels]
  | ifThen w c a b t ih =>
    intro n
    obtain ⟨h₁, h₂, h₃⟩ := ih (n+1)
    have e1 : labels (lower (.ifThen w c a b t) n).1 = labels (lower t (n+1)).1 ++ [n] := by
      simp [lower, labels_append, labels_pad, labels]
    have e2 : (lower (.ifThen w c a b t) n).2 = (lower t (n+1)).2 := rfl
    rw [e1, e2]
    refine ⟨by omega, fun l hl => ?_,
      List.nodup_append.mpr ⟨h₃, by simp, fun x hx y hy hxy => ?_⟩⟩
    · rcases List.mem_append.mp hl with hl | hl
      · have := h₂ l hl; omega
      · have := List.mem_singleton.mp hl; omega
    · have := h₂ x hx; have := List.mem_singleton.mp hy; omega
  | ifElse w c a b t e iht ihe =>
    intro n
    obtain ⟨h₁, h₂, h₃⟩ := iht (n+2)
    obtain ⟨h₄, h₅, h₆⟩ := ihe (lower t (n+2)).2
    have e1 : labels (lower (.ifElse w c a b t e) n).1 =
        labels (lower t (n+2)).1 ++ n :: (labels (lower e (lower t (n+2)).2).1 ++ [n+1]) := by
      simp [lower, labels_append, labels_pad, labels]
    have e2 : (lower (.ifElse w c a b t e) n).2 = (lower e (lower t (n+2)).2).2 := rfl
    rw [e1, e2]
    refine ⟨by omega, fun l hl => ?_, List.nodup_append.mpr ⟨h₃, List.nodup_cons.mpr
      ⟨fun hmem => ?_, List.nodup_append.mpr ⟨h₆, by simp, fun x hx y hy hxy => ?_⟩⟩,
      fun x hx y hy hxy => ?_⟩⟩
    · rcases List.mem_append.mp hl with hl | hl
      · have := h₂ l hl; omega
      · rcases List.mem_cons.mp hl with hl | hl
        · omega
        · rcases List.mem_append.mp hl with hl | hl
          · have := h₅ l hl; omega
          · have := List.mem_singleton.mp hl; omega
    · rcases List.mem_append.mp hmem with hl | hl
      · have := h₅ n hl; omega
      · have := List.mem_singleton.mp hl; omega
    · have := h₅ x hx; have := List.mem_singleton.mp hy; omega
    · have := h₂ x hx
      rcases List.mem_cons.mp hy with hy | hy
      · omega
      · rcases List.mem_append.mp hy with hy | hy
        · have := h₅ y hy; omega
        · have := List.mem_singleton.mp hy; omega
  | loop i a b body ih =>
    intro n
    obtain ⟨h₁, h₂, h₃⟩ := ih (n+2)
    have e1 : labels (lower (.loop i a b body) n).1 =
        n :: (labels (lower body (n+2)).1 ++ [n+1]) := by
      simp [lower, labels_append, labels]
    have e2 : (lower (.loop i a b body) n).2 = (lower body (n+2)).2 := rfl
    rw [e1, e2]
    refine ⟨by omega, fun l hl => ?_, List.nodup_cons.mpr
      ⟨fun hmem => ?_, List.nodup_append.mpr ⟨h₃, by simp, fun x hx y hy hxy => ?_⟩⟩⟩
    · rcases List.mem_cons.mp hl with hl | hl
      · omega
      · rcases List.mem_append.mp hl with hl | hl
        · have := h₂ l hl; omega
        · have := List.mem_singleton.mp hl; omega
    · rcases List.mem_append.mp hmem with hl | hl
      · have := h₂ n hl; omega
      · have := List.mem_singleton.mp hl; omega
    · have := h₂ x hx; have := List.mem_singleton.mp hy; omega

private theorem labels_paramCode (w : Width) (reg : Nat → Reg) (first n : Nat) :
    labels (paramCode w reg first n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [paramCode, labels_append, ih, labels]

/-- Every label of a lowered kernel is defined once. -/
theorem labels_lowerKernel (k : Kernel) : (labels (lowerKernel k)).Nodup := by
  have e : labels (lowerKernel k) = labels (lower k.body 0).1 := by
    simp [lowerKernel, prologue, coordCode, labels_append, labels_paramCode, labels]
  rw [e]; exact (lower_labels k.body 0).2.2

/-! ### The prologue -/

/-- The effect of an instruction that is not a branch, a memory access or `ret`. -/
private def exec1 (cfg : Config) (t : Thread) (ins : Instr) : Thread :=
  match Instr.act [] cfg t ins with
  | some (.internal t') => t'
  | _ => t

private def straight : Instr → Bool
  | .ldParam .. | .movSpecial .. | .mov .. | .arith .. | .shift .. | .zext .. | .trunc .. => true
  | _ => false

private theorem straight_act {ins : Instr} (h : straight ins = true) (code : List Instr)
    (cfg : Config) (t : Thread) :
    Instr.act code cfg t ins = some (.internal (exec1 cfg t ins)) ∧
      (exec1 cfg t ins).pc = t.pc + 1 ∧ (exec1 cfg t ins).halted = t.halted := by
  cases ins <;> first
    | (simp [straight] at h; done)
    | exact ⟨rfl, by simp [exec1, Instr.act], by simp [exec1, Instr.act]⟩

private theorem straight_steps {code : List Instr} {cfg : Config} :
    ∀ (c : List Instr), (∀ ins ∈ c, straight ins = true) →
    ∀ {pre post : List Instr} {t : Thread}, code = pre ++ c ++ post → t.pc = pre.length →
    t.halted = false → ∀ m : Memory,
      (system code cfg).Reaches t m [] (c.foldl (exec1 cfg) t) m ∧
      (c.foldl (exec1 cfg) t).pc = pre.length + c.length ∧
      (c.foldl (exec1 cfg) t).halted = false
  | [], _, pre, post, t, _, hpc, hl, m => ⟨.refl, by simp [hpc], hl⟩
  | ins :: c, hs, pre, post, t, hc, hpc, hl, m => by
    obtain ⟨hact, hpc', hl'⟩ := straight_act (hs ins (by simp)) code cfg t
    have h₁ := step1 (code := code) (cfg := cfg) (pre := pre) (post := c ++ post)
      (by simpa using hc) hpc hl hact m
    obtain ⟨h₂, hpc₂, hl₂⟩ := straight_steps c (fun i hi => hs i (by simp [hi]))
      (pre := pre ++ [ins]) (post := post) (t := exec1 cfg t ins) (by simpa using hc)
      (by simp [hpc', hpc]) (by rw [hl', hl]) m
    refine ⟨h₁.trans h₂, ?_, hl₂⟩
    rw [List.foldl_cons, hpc₂]
    simp only [List.length_append, List.length_cons, List.length_nil]; omega

private theorem fold_coords (cfg : Config) (t : Thread) :
    (coordCode.foldl (exec1 cfg) t).r32 (.var 0) = cfg.tx ∧
    (coordCode.foldl (exec1 cfg) t).r32 (.var 1) = cfg.ty ∧
    (∀ v, 2 ≤ v → (coordCode.foldl (exec1 cfg) t).r32 (.var v) = t.r32 (.var v)) ∧
    (coordCode.foldl (exec1 cfg) t).r64 = t.r64 := by
  refine ⟨?_, ?_, fun v hv => ?_, ?_⟩
  · rfl
  · rfl
  · have h0 : v ≠ 0 := by omega
    have h1 : v ≠ 1 := by omega
    simp [coordCode, exec1, Instr.act, update_apply, h0, h1]
  · simp [coordCode, exec1, Instr.act]

private theorem fold_param64 (cfg : Config) (first : Nat) : ∀ (n : Nat) (t : Thread),
    ((paramCode .w64 .buf first n).foldl (exec1 cfg) t).r32 = t.r32 ∧
    (∀ b, b < n → ((paramCode .w64 .buf first n).foldl (exec1 cfg) t).r64 (.buf b) =
      cfg.param64 (first + b)) ∧
    (∀ v, ((paramCode .w64 .buf first n).foldl (exec1 cfg) t).r64 (.var v) = t.r64 (.var v))
  | 0, t => ⟨rfl, fun b hb => absurd hb (Nat.not_lt_zero _), fun _ => rfl⟩
  | n+1, t => by
    obtain ⟨h32, hb, hv⟩ := fold_param64 cfg first n t
    have e : (paramCode .w64 .buf first (n+1)).foldl (exec1 cfg) t =
        (((paramCode .w64 .buf first n).foldl (exec1 cfg) t).set .w64 (.buf n)
          (cfg.param64 (first + n))).next := by
      simp only [paramCode, List.foldl_append, List.foldl_cons, List.foldl_nil] <;> rfl
    rw [e]
    refine ⟨by simp [h32], fun b hb' => ?_, fun v => ?_⟩
    · rw [Thread.next_r64, Thread.set64_r64]
      by_cases h : b = n
      · rw [h, update_same]
      · rw [update_other _ _ _ _ (by simpa using h)]; exact hb b (by omega)
    · rw [Thread.next_r64, Thread.set64_r64, update_other _ _ _ _ (by simp)]; exact hv v

private theorem fold_param32 (cfg : Config) (first : Nat) : ∀ (n : Nat) (t : Thread),
    ((paramCode .w32 (fun j => .var (2 + j)) first n).foldl (exec1 cfg) t).r64 = t.r64 ∧
    (∀ j, j < n → ((paramCode .w32 (fun j => .var (2 + j)) first n).foldl (exec1 cfg) t).r32
      (.var (2 + j)) = cfg.param32 (first + j)) ∧
    (∀ v, v < 2 ∨ 2 + n ≤ v →
      ((paramCode .w32 (fun j => .var (2 + j)) first n).foldl (exec1 cfg) t).r32 (.var v) =
        t.r32 (.var v))
  | 0, t => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | n+1, t => by
    obtain ⟨h64, hs, hv⟩ := fold_param32 cfg first n t
    have e : (paramCode .w32 (fun j => .var (2 + j)) first (n+1)).foldl (exec1 cfg) t =
        (((paramCode .w32 (fun j => .var (2 + j)) first n).foldl (exec1 cfg) t).set .w32
          (.var (2 + n)) (cfg.param32 (first + n))).next := by
      simp only [paramCode, List.foldl_append, List.foldl_cons, List.foldl_nil] <;> rfl
    rw [e]
    refine ⟨by simp [h64], fun j hj => ?_, fun v hv' => ?_⟩
    · rw [Thread.next_r32, Thread.set32_r32]
      by_cases h : j = n
      · rw [h, update_same]
      · rw [update_other _ _ _ _ (by intro e; injection e with e; omega)]
        exact hs j (by omega)
    · rw [Thread.next_r32, Thread.set32_r32,
        update_other _ _ _ _ (by intro e; injection e with e; omega)]
      exact hv v (by omega)

/-- The source state that a launch gives a thread: `tx`, `ty` and the scalar
    parameters come from the configuration, and every other variable holds
    whatever the thread's register of that variable holds. -/
def Kernel.entry (k : Kernel) (cfg : Config) (t : Thread) (m : Memory) : State where
  v32 v := if v = 0 then cfg.tx else if v = 1 then cfg.ty
    else if v < 2 + k.scalars.length then cfg.param32 (k.bufs.length + (v - 2))
    else t.r32 (.var v)
  v64 v := t.r64 (.var v)
  mem := m

private theorem entered_match (k : Kernel) {cfg : Config} {env : BufEnv}
    (hbase : ∀ b, b < k.bufs.length → cfg.param64 b = env.base b) (t : Thread)
    (hl : ((prologue k).foldl (exec1 cfg) t).halted = false) (m : Memory) :
    Match env k.bufs.length (k.entry cfg t m) ((prologue k).foldl (exec1 cfg) t) := by
  have e : (prologue k).foldl (exec1 cfg) t =
      (paramCode .w32 (fun j => .var (2 + j)) k.bufs.length k.scalars.length).foldl (exec1 cfg)
        ((paramCode .w64 .buf 0 k.bufs.length).foldl (exec1 cfg)
          (coordCode.foldl (exec1 cfg) t)) := by
    simp only [prologue, List.foldl_append]
  obtain ⟨c0, c1, cv, c64⟩ := fold_coords cfg t
  obtain ⟨p32, pb, pv⟩ := fold_param64 cfg 0 k.bufs.length (coordCode.foldl (exec1 cfg) t)
  obtain ⟨q64, qs, qv⟩ := fold_param32 cfg k.bufs.length k.scalars.length
    ((paramCode .w64 .buf 0 k.bufs.length).foldl (exec1 cfg) (coordCode.foldl (exec1 cfg) t))
  refine ⟨fun v => ?_, fun v => ?_, fun b hb => ?_, hl⟩
  · rw [e]
    show _ = (if v = 0 then cfg.tx else if v = 1 then cfg.ty
      else if v < 2 + k.scalars.length then cfg.param32 (k.bufs.length + (v - 2))
      else t.r32 (.var v))
    by_cases h0 : v = 0
    · rw [qv v (.inl (by omega)), p32, h0, c0]; simp
    · by_cases h1 : v = 1
      · rw [qv v (.inl (by omega)), p32, h1, c1]; simp
      · by_cases h2 : v < 2 + k.scalars.length
        · have := qs (v - 2) (by omega)
          rw [show 2 + (v - 2) = v by omega] at this
          rw [this]; simp [h0, h1, h2]
        · rw [qv v (.inr (by omega)), p32, cv v (by omega)]; simp [h0, h1, h2]
  · rw [e]
    show _ = t.r64 (.var v)
    rw [q64, pv v, c64]
  · rw [e, q64, pb b hb, Nat.zero_add]; exact hbase b hb

/-! ### Kernels -/

/-- **Semantic preservation for one thread.** Let `k` be a kernel that
    refers only to its declared variables and buffers, and let a thread
    start at the first instruction of its lowering with the device pointer
    parameters equal to the buffer bases of `env`. If the body of `k`,
    started with the thread's coordinates and scalar parameters, runs to
    completion without a bounds fault, then the PTX thread performs the
    same loads and stores in the same order and executes `ret` with the
    same memory and the same values in every variable. -/
theorem Kernel.preserved (k : Kernel) (wf : k.wf = true) {cfg : Config} {env : BufEnv}
    (hbase : ∀ b, b < k.bufs.length → cfg.param64 b = env.base b)
    {t : Thread} (hpc : t.pc = 0) (hlive : t.halted = false) {m : Memory} {tr : Trace}
    {σ' : State} (h : Runs env k.body (k.entry cfg t m) tr σ') :
    ∃ t', (system (lowerKernel k) cfg).Reaches t m tr t' σ'.mem ∧ t'.halted = true ∧
      (∀ v, t'.r32 (.var v) = σ'.v32 v) ∧ (∀ v, t'.r64 (.var v) = σ'.v64 v) := by
  have hcoord : ∀ ins ∈ coordCode, straight ins = true := by decide
  have hs : ∀ ins ∈ prologue k, straight ins = true := by
    have hp : ∀ (w : Width) (reg : Nat → Reg) (first n : Nat),
        ∀ ins ∈ paramCode w reg first n, straight ins = true := by
      intro w reg first n
      induction n with
      | zero => intro ins hi; cases hi
      | succ n ih =>
        intro ins hi
        rcases List.mem_append.mp hi with hi | hi
        · exact ih ins hi
        · rw [List.mem_singleton.mp hi]; rfl
    intro ins hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact hcoord ins hi
      · exact hp _ _ _ _ ins hi
    · exact hp _ _ _ _ ins hi
  obtain ⟨hr₀, hpc₀, hl₀⟩ := straight_steps (code := lowerKernel k) (cfg := cfg) (prologue k) hs
    (pre := []) (post := (lower k.body 0).1 ++ [.ret]) (t := t) (by simp [lowerKernel])
    (by simpa using hpc) hlive m
  have hm₀ := entered_match k hbase t hl₀ m
  obtain ⟨t₁, hr₁, hm₁, hpc₁⟩ := sim (code := lowerKernel k) (cfg := cfg) (n32 := k.n32)
    (n64 := k.locals64.length) (labels_lowerKernel k) h wf 0 (prologue k) [.ret] _ rfl hm₀
    (by simpa using hpc₀)
  have hr₂ := step1 (code := lowerKernel k) (cfg := cfg)
    (pre := prologue k ++ (lower k.body 0).1) (post := []) (ins := .ret) (t := t₁)
    (t' := {t₁ with halted := true}) (by simp [lowerKernel]) (by simpa using hpc₁) hm₁.live
    (by rfl) σ'.mem
  exact ⟨{t₁ with halted := true}, by simpa using (hr₀.trans hr₁).trans hr₂, rfl, hm₁.v32,
    hm₁.v64⟩

end Kern
