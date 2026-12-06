import Proofs.Kern.Basic

/-! Threads over shared memory, and launch non-interference.

A thread's next action depends only on its private state: an internal
step, a load of one cell, or a store to one cell. A launch is a finite
family of threads that take such steps in any order over one memory. If the
cells each thread loads and stores when run alone from the initial memory
are never stored by another thread, every interleaving that runs all
threads to completion ends in the same memory and thread states, namely
those of the solo runs; running the threads one after another in any order
is one such interleaving. Nothing here is specific to PTX. -/
namespace Kern

/-- The next step of a thread, determined by its private state alone. -/
inductive Action (τ : Type)
  | internal (t : τ)
  /-- load cell `a` and continue with its value -/
  | load (a : Addr) (k : U32 → τ)
  /-- store `v` to cell `a` -/
  | store (a : Addr) (v : U32) (t : τ)

/-- A deterministic thread: `act` is `none` when the thread cannot step,
    which includes every halted thread. -/
structure System (τ : Type) where
  act : τ → Option (Action τ)
  halted : τ → Bool
  halted_act : ∀ t, halted t = true → act t = none

namespace System
variable {τ : Type} (S : System τ)

/-- One small step against a memory, with the cell it touched. -/
def step (t : τ) (m : Memory) : Option (Trace × τ × Memory) :=
  match S.act t with
  | none => none
  | some (.internal t') => some ([], t', m)
  | some (.load a k) => some ([.read a], k (m a), m)
  | some (.store a v t') => some ([.write a], t', update m a v)

/-- `Steps n t m tr t' m'`: exactly `n` small steps with accesses `tr`. -/
inductive Steps : Nat → τ → Memory → Trace → τ → Memory → Prop
  | refl {t m} : Steps 0 t m [] t m
  | step {n t m ev t' m' tr t'' m''} : S.step t m = some (ev, t', m') →
    Steps n t' m' tr t'' m'' → Steps (n+1) t m (ev ++ tr) t'' m''

variable {S}

theorem Steps.single {t m ev t' m'} (h : S.step t m = some (ev, t', m')) :
    S.Steps 1 t m ev t' m' := by
  simpa using Steps.step h Steps.refl

theorem Steps.trans {n₁ n₂ t m tr₁ t' m' tr₂ t'' m''} (h₁ : S.Steps n₁ t m tr₁ t' m')
    (h₂ : S.Steps n₂ t' m' tr₂ t'' m'') : S.Steps (n₁ + n₂) t m (tr₁ ++ tr₂) t'' m'' := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih =>
    have := Steps.step hs (ih h₂)
    simpa [Nat.add_right_comm, List.append_assoc] using this

theorem step_halted {t m} (h : S.halted t = true) : S.step t m = none := by
  simp [step, S.halted_act t h]

/-- A halted thread takes no steps. -/
theorem Steps.of_halted {n t m tr t' m'} (h : S.Steps n t m tr t' m')
    (halt : S.halted t = true) : n = 0 ∧ tr = [] ∧ t' = t ∧ m' = m := by
  cases h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | step hs _ => rw [step_halted halt] at hs; cases hs

theorem Steps.inv_zero {t m tr t' m'} (h : S.Steps 0 t m tr t' m') :
    tr = [] ∧ t' = t ∧ m' = m := by
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem Steps.inv_succ {n t m tr t' m'} (h : S.Steps (n+1) t m tr t' m') :
    ∃ ev t₁ m₁ tr', S.step t m = some (ev, t₁, m₁) ∧ S.Steps n t₁ m₁ tr' t' m' ∧
      tr = ev ++ tr' := by
  cases h with
  | step hs rest => exact ⟨_, _, _, _, hs, rest, rfl⟩

/-- Some number of small steps. -/
def Reaches (S : System τ) (t : τ) (m : Memory) (tr : Trace) (t' : τ) (m' : Memory) : Prop :=
  ∃ n, S.Steps n t m tr t' m'

theorem Reaches.refl {t m} : S.Reaches t m [] t m := ⟨0, .refl⟩

theorem Reaches.trans {t m tr₁ t' m' tr₂ t'' m''} (h₁ : S.Reaches t m tr₁ t' m')
    (h₂ : S.Reaches t' m' tr₂ t'' m'') : S.Reaches t m (tr₁ ++ tr₂) t'' m'' := by
  obtain ⟨n₁, h₁⟩ := h₁
  obtain ⟨n₂, h₂⟩ := h₂
  exact ⟨n₁ + n₂, h₁.trans h₂⟩

theorem Reaches.internal {t t'} (h : S.act t = some (.internal t')) (m : Memory) :
    S.Reaches t m [] t' m :=
  ⟨1, Steps.single (by simp [step, h])⟩

theorem Reaches.load {t a k} (h : S.act t = some (.load a k)) (m : Memory) :
    S.Reaches t m [.read a] (k (m a)) m :=
  ⟨1, Steps.single (by simp [step, h])⟩

theorem Reaches.store {t a v t'} (h : S.act t = some (.store a v t')) (m : Memory) :
    S.Reaches t m [.write a] t' (update m a v) :=
  ⟨1, Steps.single (by simp [step, h])⟩

end System

/-- The threads' private states and the memory they share. -/
structure Launch (τ : Type) where
  thr : Nat → τ
  mem : Memory

/-- Some thread `i < N` takes one step. -/
inductive LStep {τ : Type} (S : Nat → System τ) (N : Nat) : Launch τ → Launch τ → Prop
  | mk {L : Launch τ} {i ev t' m'} : i < N → (S i).step (L.thr i) L.mem = some (ev, t', m') →
    LStep S N L ⟨update L.thr i t', m'⟩

/-- An interleaving of `n` steps. -/
inductive LSteps {τ : Type} (S : Nat → System τ) (N : Nat) : Nat → Launch τ → Launch τ → Prop
  | refl {L} : LSteps S N 0 L L
  | step {n L L' L''} : LStep S N L L' → LSteps S N n L' L'' → LSteps S N (n+1) L L''

theorem LSteps.trans {τ : Type} {S : Nat → System τ} {N n₁ n₂ : Nat} {L L' L'' : Launch τ}
    (h₁ : LSteps S N n₁ L L') (h₂ : LSteps S N n₂ L' L'') : LSteps S N (n₁ + n₂) L L'' := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih => simpa [Nat.add_right_comm] using LSteps.step hs (ih h₂)

/-- Sum of `k i` over the threads `i < N`. -/
def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, k => total n k + k n

private theorem total_update {N i : Nat} (k : Nat → Nat) (v : Nat) (h : N ≤ i) :
    total N (update k i v) = total N k := by
  induction N with
  | zero => rfl
  | succ n ih => rw [total, total, ih (by omega), update_other _ _ _ _ (by omega)]

private theorem total_bump {N i : Nat} (k : Nat → Nat) (h : i < N) :
    total N (update k i (k i + 1)) = total N k + 1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [total, total]
    by_cases hi : i = n
    · subst hi
      rw [total_update _ _ (Nat.le_refl _), update_same]; omega
    · rw [ih (by omega), update_other _ _ _ _ (fun h => hi h.symm)]; omega

private theorem total_le {N : Nat} {k l : Nat → Nat} (h : ∀ i, i < N → k i ≤ l i) :
    total N k ≤ total N l := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [total]; omega

private theorem total_congr {N : Nat} {k l : Nat → Nat} (h : ∀ i, i < N → k i = l i) :
    total N k = total N l := by
  induction N with
  | zero => rfl
  | succ n ih => rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem total_zero (N : Nat) : total N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [total, ih]

theorem update_idem [DecidableEq α] (f : α → β) (k : α) (v w : β) :
    update (update f k v) k w = update f k w := by
  funext j; by_cases h : j = k <;> simp [update, h]

theorem update_eq_self [DecidableEq α] (f : α → β) (k : α) : update f k (f k) = f := by
  funext j; by_cases h : j = k <;> simp [update, h]

/-- The solo behaviour of every thread of a launch: thread `i` run alone from
    the initial memory halts after `len i` steps in state `final i` with
    memory `fmem i`, loading only cells of `R i` and storing only cells of
    `W i`; and no thread stores a cell that another thread loads or stores. -/
structure Solo {τ : Type} (S : Nat → System τ) (N : Nat) (L₀ : Launch τ) where
  len : Nat → Nat
  trace : Nat → Trace
  final : Nat → τ
  fmem : Nat → Memory
  R : Nat → Addr → Prop
  W : Nat → Addr → Prop
  run : ∀ i, i < N → (S i).Steps (len i) (L₀.thr i) L₀.mem (trace i) (final i) (fmem i)
  halted : ∀ i, i < N → (S i).halted (final i) = true
  within : ∀ i, i < N → Within (R i) (W i) (trace i)
  disjoint : ∀ i j, i < N → j < N → i ≠ j → ∀ a, W i a → ¬ R j a ∧ ¬ W j a

namespace Solo
variable {τ : Type} {S : Nat → System τ} {N : Nat} {L₀ : Launch τ}

/-- Thread `i` has taken the first `k` steps of its solo run, and the shared
    memory agrees with its solo memory on its whole footprint. -/
structure Tracks (P : Solo S N L₀) (L : Launch τ) (i k : Nat) : Prop where
  le : k ≤ P.len i
  split : ∃ tr₁ tr₂ mi, (S i).Steps k (L₀.thr i) L₀.mem tr₁ (L.thr i) mi ∧
    (S i).Steps (P.len i - k) (L.thr i) mi tr₂ (P.final i) (P.fmem i) ∧
    P.trace i = tr₁ ++ tr₂ ∧ ∀ a, P.R i a ∨ P.W i a → L.mem a = mi a

/-- State of an interleaving after `n` steps: every thread is somewhere on
    its own solo run, and cells outside all write sets are untouched. -/
structure Inv (P : Solo S N L₀) (n : Nat) (L : Launch τ) : Prop where
  threads : ∃ k : Nat → Nat, total N k = n ∧ ∀ i, i < N → P.Tracks L i (k i)
  frame : ∀ a, (∀ i, i < N → ¬ P.W i a) → L.mem a = L₀.mem a

theorem inv_init (P : Solo S N L₀) : P.Inv 0 L₀ := by
  refine ⟨⟨fun _ => 0, ?_, fun i hi => ⟨Nat.zero_le _, [], P.trace i, L₀.mem, .refl, ?_, rfl, fun _ _ => rfl⟩⟩,
    fun _ _ => rfl⟩
  · exact total_zero N
  · simpa using P.run i hi

/-- One step of any thread keeps every thread on its solo run. -/
theorem Inv.step (P : Solo S N L₀) {n : Nat} {L L' : Launch τ} (inv : P.Inv n L)
    (hs : LStep S N L L') : P.Inv (n+1) L' := by
  obtain ⟨⟨k, hk, tracks⟩, frame⟩ := inv
  cases hs with
  | @mk i ev t' m' hi hstep =>
  obtain ⟨hle, tr₁, tr₂, mi, pre, suf, htr, agree⟩ := tracks i hi
  -- The solo run has a next step too, from the same private state.
  have hlt : k i < P.len i := by
    rcases Nat.lt_or_ge (k i) (P.len i) with h | h
    · exact h
    · have h0 : P.len i - k i = 0 := by omega
      rw [h0] at suf
      obtain ⟨_, ht, _⟩ := suf.inv_zero
      rw [System.step_halted (ht ▸ P.halted i hi)] at hstep
      cases hstep
  obtain ⟨r, hr⟩ : ∃ r, P.len i - k i = r + 1 := ⟨P.len i - k i - 1, by omega⟩
  rw [hr] at suf
  obtain ⟨ev₂, t₂, m₂, tr₂', hsolo, rest, rfl⟩ := suf.inv_succ
  have within := P.within i hi
  rw [htr] at within
  have hev := (Within.of_append (Within.of_append within).2).1
  -- Both steps are the same action; compare their effects.
  have key : ev = ev₂ ∧ t' = t₂ ∧ (∀ a, P.R i a ∨ P.W i a → m' a = m₂ a) ∧
      (∀ a, m' a ≠ L.mem a → P.W i a) := by
    unfold System.step at hstep hsolo
    cases hact : (S i).act (L.thr i) with
    | none => rw [hact] at hstep; cases hstep
    | some action =>
      rw [hact] at hstep hsolo
      cases action with
      | internal u =>
        cases hstep; cases hsolo
        exact ⟨rfl, rfl, agree, fun a h => absurd rfl h⟩
      | load a κ =>
        cases hstep; cases hsolo
        have hr : P.R i a := hev (.read a) (List.mem_singleton.mpr rfl)
        exact ⟨rfl, by rw [agree a (.inl hr)], agree, fun a h => absurd rfl h⟩
      | store a v u =>
        cases hstep; cases hsolo
        have hw : P.W i a := hev (.write a) (List.mem_singleton.mpr rfl)
        refine ⟨rfl, rfl, fun b hb => ?_, fun b hb => ?_⟩
        · by_cases h : b = a
          · rw [h, update_same, update_same]
          · rw [update_other _ _ _ _ h, update_other _ _ _ _ h, agree b hb]
        · by_cases h : b = a
          · exact h ▸ hw
          · exact absurd (update_other _ _ _ _ h) hb
  obtain ⟨rfl, rfl, hmem, hwrote⟩ := key
  have unchanged : ∀ j, j < N → j ≠ i → ∀ a, P.R j a ∨ P.W j a → m' a = L.mem a := by
    intro j hj hji a ha
    apply Classical.byContradiction
    intro hne
    have := P.disjoint i j hi hj (fun h => hji h.symm) a (hwrote a hne)
    exact ha.elim this.1 this.2
  refine ⟨⟨update k i (k i + 1), by rw [total_bump k hi, hk], fun j hj => ?_⟩, fun a ha => ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [update_same]
      refine ⟨by omega, tr₁ ++ ev, tr₂', m₂, ?_, ?_, by rw [htr, List.append_assoc], ?_⟩
      · simpa [update_same] using pre.trans (System.Steps.single hsolo)
      · have : P.len j - (k j + 1) = r := by omega
        simpa [update_same, this] using rest
      · exact hmem
    · obtain ⟨hle', s₁, s₂, mj, pre', suf', htr', agree'⟩ := tracks j hj
      rw [update_other _ _ _ _ hji]
      refine ⟨hle', s₁, s₂, mj, ?_, ?_, htr', fun a ha => ?_⟩
      · simpa [update_other _ _ _ _ hji] using pre'
      · simpa [update_other _ _ _ _ hji] using suf'
      · show m' a = mj a
        rw [unchanged j hj hji a ha, agree' a ha]
  · show m' a = L₀.mem a
    rw [← frame a ha]
    apply Classical.byContradiction
    intro hne
    exact ha i hi (hwrote a hne)

theorem Inv.steps (P : Solo S N L₀) {n₀ n : Nat} {L L' : Launch τ} (inv : P.Inv n₀ L)
    (h : LSteps S N n L L') : P.Inv (n₀ + n) L' := by
  induction h generalizing n₀ with
  | refl => exact inv
  | step hs _ ih => simpa [Nat.add_assoc, Nat.add_comm 1] using ih (inv.step P hs)

/-- Every interleaving from the initial launch state is made of solo steps. -/
theorem reach (P : Solo S N L₀) {n : Nat} {L : Launch τ} (h : LSteps S N n L₀ L) : P.Inv n L := by
  simpa using (inv_init P).steps P h

/-- **Launch non-interference.** An interleaving that runs every thread to
    its halt took exactly the solo steps, left every thread in its solo
    final state, and produced the memory that holds each thread's solo
    result on that thread's footprint and the initial contents elsewhere. -/
theorem complete (P : Solo S N L₀) {n : Nat} {L : Launch τ} (h : LSteps S N n L₀ L)
    (done : ∀ i, i < N → (S i).halted (L.thr i) = true) :
    n = total N P.len ∧
    (∀ i, i < N → L.thr i = P.final i) ∧
    (∀ i, i < N → ∀ a, P.R i a ∨ P.W i a → L.mem a = P.fmem i a) ∧
    (∀ a, (∀ i, i < N → ¬ P.W i a) → L.mem a = L₀.mem a) := by
  obtain ⟨⟨k, hk, tracks⟩, frame⟩ := P.reach h
  have fin : ∀ i, i < N → k i = P.len i ∧ L.thr i = P.final i ∧
      ∀ a, P.R i a ∨ P.W i a → L.mem a = P.fmem i a := by
    intro i hi
    obtain ⟨hle, _, _, mi, _, suf, _, agree⟩ := tracks i hi
    obtain ⟨h0, _, ht, hm⟩ := suf.of_halted (done i hi)
    exact ⟨by omega, ht.symm, fun a ha => by rw [agree a ha, hm]⟩
  exact ⟨by rw [← hk]; exact total_congr (fun i hi => (fin i hi).1),
    fun i hi => (fin i hi).2.1, fun i hi => (fin i hi).2.2, frame⟩

/-- Two complete interleavings agree on the whole memory and on every thread. -/
theorem confluent (P : Solo S N L₀) {n n' : Nat} {L L' : Launch τ}
    (h : LSteps S N n L₀ L) (done : ∀ i, i < N → (S i).halted (L.thr i) = true)
    (h' : LSteps S N n' L₀ L') (done' : ∀ i, i < N → (S i).halted (L'.thr i) = true) :
    n = n' ∧ L.mem = L'.mem ∧ ∀ i, i < N → L.thr i = L'.thr i := by
  obtain ⟨hn, ht, hw, hf⟩ := P.complete h done
  obtain ⟨hn', ht', hw', hf'⟩ := P.complete h' done'
  refine ⟨by rw [hn, hn'], funext fun a => ?_, fun i hi => by rw [ht i hi, ht' i hi]⟩
  by_cases hex : ∃ i, i < N ∧ P.W i a
  · obtain ⟨i, hi, hwa⟩ := hex
    rw [hw i hi a (.inr hwa), hw' i hi a (.inr hwa)]
  · have : ∀ i, i < N → ¬ P.W i a := fun i hi hwa => hex ⟨i, hi, hwa⟩
    rw [hf a this, hf' a this]

/-- No interleaving is longer than the solo runs together. -/
theorem bounded (P : Solo S N L₀) {n : Nat} {L : Launch τ} (h : LSteps S N n L₀ L) :
    n ≤ total N P.len := by
  obtain ⟨⟨k, hk, tracks⟩, _⟩ := P.reach h
  rw [← hk]
  exact total_le (fun i hi => (tracks i hi).le)

/-- An interleaving never gets stuck: either every thread has halted or
    some thread can step. With `bounded`, every maximal interleaving is
    therefore complete. -/
theorem progress (P : Solo S N L₀) {n : Nat} {L : Launch τ} (h : LSteps S N n L₀ L) :
    (∀ i, i < N → (S i).halted (L.thr i) = true) ∨ ∃ L', LStep S N L L' := by
  obtain ⟨⟨k, _, tracks⟩, _⟩ := P.reach h
  by_cases hex : ∃ i, i < N ∧ k i < P.len i
  · obtain ⟨i, hi, hlt⟩ := hex
    obtain ⟨_, _, _, mi, _, suf, _, _⟩ := tracks i hi
    obtain ⟨r, hr⟩ : ∃ r, P.len i - k i = r + 1 := ⟨P.len i - k i - 1, by omega⟩
    rw [hr] at suf
    obtain ⟨_, _, _, _, hsolo, _, _⟩ := suf.inv_succ
    right
    unfold System.step at hsolo
    cases hact : (S i).act (L.thr i) with
    | none => rw [hact] at hsolo; cases hsolo
    | some action =>
      have : ∃ r, (S i).step (L.thr i) L.mem = some r := by
        unfold System.step; rw [hact]; cases action <;> exact ⟨_, rfl⟩
      obtain ⟨⟨ev, t', m'⟩, hr⟩ := this
      exact ⟨_, LStep.mk hi hr⟩
  · left
    intro i hi
    obtain ⟨hle, _, _, mi, _, suf, _, _⟩ := tracks i hi
    have h0 : P.len i - k i = 0 := by
      have : ¬ k i < P.len i := fun hlt => hex ⟨i, hi, hlt⟩
      omega
    rw [h0] at suf
    obtain ⟨_, ht, _⟩ := suf.inv_zero
    exact ht ▸ P.halted i hi

end Solo

/-! ### One thread after another -/

/-- Run the listed threads to completion one at a time, in list order. -/
inductive SeqRun {τ : Type} (S : Nat → System τ) : List Nat → Launch τ → Launch τ → Prop
  | nil {L} : SeqRun S [] L L
  | cons {i is L n tr t' m' L'} : (S i).Steps n (L.thr i) L.mem tr t' m' →
    (S i).halted t' = true → SeqRun S is ⟨update L.thr i t', m'⟩ L' → SeqRun S (i :: is) L L'

/-- A solo run inside a launch is an interleaving. -/
theorem LSteps.of_solo {τ : Type} {S : Nat → System τ} {N i n : Nat} (hi : i < N)
    {t : τ} {m : Memory} {tr : Trace} {t' : τ} {m' : Memory}
    (h : (S i).Steps n t m tr t' m') :
    ∀ thr : Nat → τ, thr i = t → LSteps S N n ⟨thr, m⟩ ⟨update thr i t', m'⟩ := by
  induction h with
  | refl => intro thr ht; rw [← ht, update_eq_self]; exact .refl
  | @step n t m ev t₁ m₁ tr t₂ m₂ hs _ ih =>
    intro thr ht
    have hs' : (S i).step (thr i) m = some (ev, t₁, m₁) := by rw [ht]; exact hs
    have h1 : LStep S N ⟨thr, m⟩ ⟨update thr i t₁, m₁⟩ := LStep.mk (L := ⟨thr, m⟩) hi hs'
    have h2 := ih (update thr i t₁) (update_same _ _ _)
    rw [update_idem] at h2
    exact .step h1 h2

theorem SeqRun.interleaving {τ : Type} {S : Nat → System τ} {N : Nat} {order : List Nat}
    {L L' : Launch τ} (h : SeqRun S order L L') (hN : ∀ i ∈ order, i < N) :
    ∃ n, LSteps S N n L L' := by
  induction h with
  | nil => exact ⟨0, .refl⟩
  | @cons i is L n tr t' m' L' hrun _ _ ih =>
    obtain ⟨n', hn'⟩ := ih (fun j hj => hN j (List.mem_cons_of_mem _ hj))
    exact ⟨n + n', (LSteps.of_solo (hN i List.mem_cons_self) hrun L.thr rfl).trans hn'⟩

theorem SeqRun.halted {τ : Type} {S : Nat → System τ} {order : List Nat}
    {L L' : Launch τ} (h : SeqRun S order L L') (j : Nat)
    (hj : (S j).halted (L.thr j) = true ∨ j ∈ order) : (S j).halted (L'.thr j) = true := by
  induction h with
  | nil => exact hj.elim id (fun h => nomatch h)
  | @cons i is L n tr t' m' L' hrun halt _ ih =>
    apply ih
    by_cases hji : j = i
    · subst hji; left; simpa [update_same] using halt
    · rcases hj with hj | hj
      · left; simpa [update_other _ _ _ _ hji] using hj
      · right
        rcases List.mem_cons.mp hj with h | h
        · exact absurd h hji
        · exact h

/-- Running the threads one after another, in any order that covers them
    all, gives the memory and thread states of every complete interleaving. -/
theorem Solo.sequential {τ : Type} {S : Nat → System τ} {N : Nat} {L₀ : Launch τ}
    (P : Solo S N L₀) {order : List Nat} {L : Launch τ} (h : SeqRun S order L₀ L)
    (inN : ∀ i ∈ order, i < N) (covers : ∀ i, i < N → i ∈ order) :
    (∀ i, i < N → L.thr i = P.final i) ∧
    (∀ i, i < N → ∀ a, P.R i a ∨ P.W i a → L.mem a = P.fmem i a) ∧
    (∀ a, (∀ i, i < N → ¬ P.W i a) → L.mem a = L₀.mem a) := by
  obtain ⟨n, hn⟩ := h.interleaving inN
  exact (P.complete hn (fun i hi => h.halted i (.inr (covers i hi)))).2

end Kern
