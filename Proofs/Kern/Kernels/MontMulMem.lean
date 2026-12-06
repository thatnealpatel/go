import Proofs.Kern.Logic
import Proofs.Arith.Mont.MontMul

/-! Memory vocabulary for the Montgomery kernel proofs.

The arithmetic model of `Proofs/Arith/Mont` works on limb vectors
`Nat → BitVec 32`; a kernel works on cells of device memory named by byte
address. This file relates the two: a run of consecutive elements of a
buffer (`Span`), its cells (`InSpan`), its contents as a limb vector
(`limbs`), and when cells are different. It also has the counted-loop rule
in the form the kernel loops use, and the weakest precondition of
loop-free code with the rewrite rules to execute it symbolically. Nothing
here mentions a particular kernel. The names live in `Kern.Mont`, for the Montgomery kernels. -/
namespace Kern.Mont
open Arith.Mont (Limbs upd)

/-! ### u32 indices -/

theorem ofNat_succ (j : Nat) : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem add_ofNat_zero (o : U32) : o + BitVec.ofNat 32 0 = o := BitVec.add_zero o

theorem add_ofNat_succ (o : U32) (j : Nat) :
    o + BitVec.ofNat 32 j + 1 = o + BitVec.ofNat 32 (j + 1) := by
  rw [← ofNat_succ, BitVec.add_assoc]

/-- `ix = ix - 1` on an index `o + j` with `j ≥ 1`. -/
theorem add_ofNat_sub_one (o : U32) {j : Nat} (hj : 1 ≤ j) :
    o + BitVec.ofNat 32 j - 1 = o + BitVec.ofNat 32 (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [← ofNat_succ, Nat.add_sub_cancel, ← BitVec.add_assoc, BitVec.add_sub_cancel]

/-- The value of a u32 sum or product that does not wrap. -/
theorem toNat_add_lt {a b : U32} (h : a.toNat + b.toNat < 2^32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_mul_lt {a b : U32} (h : a.toNat * b.toNat < 2^32) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem ofNat_toNat (a : U32) : BitVec.ofNat 32 a.toNat = a :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt a.isLt)

/-! ### Comparisons -/

theorem cmp_lt_true {n : Nat} (a b : BitVec n) : (Cmp.eval .lt a b = true) = (a < b) := by
  simp [Cmp.eval, BitVec.lt_def]
theorem cmp_lt_false {n : Nat} (a b : BitVec n) : (Cmp.eval .lt a b = false) = (¬ a < b) := by
  simp [Cmp.eval, BitVec.lt_def]
theorem cmp_eq_true {n : Nat} (a b : BitVec n) : (Cmp.eval .eq a b = true) = (a = b) := by
  simp [Cmp.eval]
theorem cmp_eq_false {n : Nat} (a b : BitVec n) : (Cmp.eval .eq a b = false) = (¬ a = b) := by
  simp [Cmp.eval]
theorem cmp_ne_true {n : Nat} (a b : BitVec n) : (Cmp.eval .ne a b = true) = (¬ a = b) := by
  simp [Cmp.eval]
theorem cmp_ne_false {n : Nat} (a b : BitVec n) : (Cmp.eval .ne a b = false) = (a = b) := by
  simp [Cmp.eval]

/-! ### Spans of a buffer -/

/-- Elements `o, o+1, …, o+n-1` of buffer `b` exist, and their u32 indices
    `o + j` do not wrap. -/
structure Span (env : BufEnv) (b : Nat) (o : U32) (n : Nat) : Prop where
  len : o.toNat + n ≤ env.len b
  u32 : o.toNat + n ≤ 2^32

/-- `a` is one of the cells `b[o], …, b[o+n-1]`. -/
def InSpan (env : BufEnv) (b : Nat) (o : U32) (n : Nat) (a : Addr) : Prop :=
  ∃ j, j < n ∧ a = env.addr b (o + BitVec.ofNat 32 j)

/-- The contents `b[o], b[o+1], …` of memory `μ` as a limb vector. Only the
    indices inside a `Span` are meaningful. -/
def limbs (env : BufEnv) (μ : Memory) (b : Nat) (o : U32) : Limbs :=
  fun j => μ (env.addr b (o + BitVec.ofNat 32 j))

/-- Buffers `b` and `c` have no cell in common. -/
def Apart (env : BufEnv) (b c : Nat) : Prop :=
  ∀ i j : U32, i.toNat < env.len b → j.toNat < env.len c → env.addr b i ≠ env.addr c j

theorem Apart.symm {env : BufEnv} {b c : Nat} (h : Apart env b c) : Apart env c b :=
  fun i j hi hj e => h j i hj hi e.symm

/-- Valid buffers occupying separate address ranges have no cell in common. -/
theorem Apart.of_le {env : BufEnv} {nb b c : Nat} (valid : env.Valid nb) (hb : b < nb)
    (hc : c < nb) (h : (env.base b).toNat + 4 * env.len b ≤ (env.base c).toNat) :
    Apart env b c := by
  intro i j hi hj e
  have := congrArg BitVec.toNat e
  rw [env.addr_toNat valid hb hi, env.addr_toNat valid hc hj] at this
  omega

namespace Span
variable {env : BufEnv} {b : Nat} {o : U32} {n : Nat}

theorem toNat (h : Span env b o n) {j : Nat} (hj : j < n) :
    (o + BitVec.ofNat 32 j).toNat = o.toNat + j := by
  have := h.u32
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^32),
    Nat.mod_eq_of_lt (by omega)]

/-- Element `o + j` is in bounds. -/
theorem inb (h : Span env b o n) {j : Nat} (hj : j < n) :
    (o + BitVec.ofNat 32 j).toNat < env.len b := by
  have := h.len
  rw [h.toNat hj]; omega

theorem mono (h : Span env b o n) {k : Nat} (hk : k ≤ n) : Span env b o k :=
  ⟨by have := h.len; omega, by have := h.u32; omega⟩

/-- Cells of spans of one valid buffer at different indices are different. -/
theorem ne {nb : Nat} (valid : env.Valid nb) (hb : b < nb) (h : Span env b o n) {o' : U32}
    {n' : Nat} (h' : Span env b o' n') {j k : Nat} (hj : j < n) (hk : k < n')
    (hne : o.toNat + j ≠ o'.toNat + k) :
    env.addr b (o + BitVec.ofNat 32 j) ≠ env.addr b (o' + BitVec.ofNat 32 k) := by
  intro e
  have := congrArg BitVec.toNat (env.addr_inj valid hb (h.inb hj) (h'.inb hk) e)
  rw [h.toNat hj, h'.toNat hk] at this
  exact hne this

/-- Different elements of a span are different cells. -/
theorem inj {nb : Nat} (valid : env.Valid nb) (hb : b < nb) (h : Span env b o n) {j k : Nat}
    (hj : j < n) (hk : k < n)
    (e : env.addr b (o + BitVec.ofNat 32 j) = env.addr b (o + BitVec.ofNat 32 k)) : j = k := by
  apply Classical.byContradiction
  intro hne
  exact h.ne valid hb h hj hk (by omega) e

/-- A cell of a span is not a cell of a buffer apart from it. -/
theorem apart (h : Span env b o n) {c : Nat} (ha : Apart env b c) {j : Nat} (hj : j < n)
    {i : U32} (hi : i.toNat < env.len c) : env.addr b (o + BitVec.ofNat 32 j) ≠ env.addr c i :=
  ha _ _ (h.inb hj) hi

end Span

/-- Slots `k ≠ k'` of `n` limbs do not share an index. -/
theorem slot_ne {k k' n j j' : Nat} (h : k ≠ k') (hj : j < n) (hj' : j' < n) :
    k * n + j ≠ k' * n + j' := by
  intro e
  have key : ∀ a r, r < n → (a * n + r) / n = a := by
    intro a r hr
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
  exact h ((key k j hj).symm.trans ((congrArg (· / n) e).trans (key k' j' hj')))

/-! ### Counted loops -/

/-- `Triple.count` for a loop that starts at `lo` and makes exactly `n`
    iterations: `J k` describes the state at the test after `k` iterations,
    when the loop variable is `lo + k` and the bound is `lo + n`. -/
theorem Triple.countFrom {env : BufEnv} {R W : Addr → Prop} {P Q : State → Prop} {i : Nat}
    {a b : Opd .w32} {body : Stmt} (J : Nat → State → Prop) (lo n : Nat)
    (hinit : ∀ σ, P σ → J 0 (σ.set .w32 i (a.eval σ)))
    (hvar : ∀ k σ, k ≤ n → J k σ → (σ.v32 i).toNat = lo + k ∧ (b.eval σ).toNat = lo + n)
    (hbody : ∀ k, k < n →
      Triple env R W (J k) body (fun σ => J (k+1) (σ.set .w32 i (σ.v32 i + 1))))
    (hexit : ∀ σ, J n σ → Q σ) :
    Triple env R W P (.loop i a b body) Q := by
  refine Triple.count (fun j σ => ∃ k, j = lo + k ∧ k ≤ n ∧ J k σ) (lo + n) ?_ ?_ ?_ ?_
  · intro σ hσ
    have h0 := hinit σ hσ
    have := (hvar 0 _ (Nat.zero_le n) h0).1
    rw [State.set32_v32, update_same] at this
    exact ⟨0, this, Nat.zero_le n, h0⟩
  · rintro j σ ⟨k, rfl, hk, hJ⟩
    exact hvar k σ hk hJ
  · intro j hj σ ⟨k, hjk, hk, hJ⟩
    obtain ⟨tr, σ', hr, hw, hJ'⟩ := hbody k (by omega) σ hJ
    exact ⟨tr, σ', hr, hw, k + 1, by omega, by omega, hJ'⟩
  · rintro j σ ⟨k, rfl, hk, hJ⟩ hj
    have : k = n := by omega
    subst this
    exact hexit σ hJ

/-! ### Loop-free code

`wp` computes the weakest precondition of a block without loops, so that a
block is one proof obligation about its initial state (one per path through
its conditionals). `Triple.peel` does the same for the first `k` statements
of a sequence and leaves the rest to another rule. -/

/-- Weakest precondition of loop-free code inside the footprint `R`, `W`;
    `False` on loops. -/
def wp (env : BufEnv) (R W : Addr → Prop) : Stmt → (State → Prop) → State → Prop
  | .skip, Q, σ => Q σ
  | .seq s t, Q, σ => wp env R W s (wp env R W t Q) σ
  | .decl w v n, Q, σ => Q (σ.set w v n)
  | .assign w v a, Q, σ => Q (σ.set w v (a.eval σ))
  | .bin w v op a b, Q, σ => Q (σ.set w v (op.eval (a.eval σ) (b.eval σ)))
  | .shift w v op a c, Q, σ => Q (σ.set w v (op.eval (a.eval σ) c.toNat))
  | .widen v a, Q, σ => Q (σ.set .w64 v ((a.eval σ).setWidth 64))
  | .narrow v a, Q, σ => Q (σ.set .w32 v ((a.eval σ).setWidth 32))
  | .load v b i, Q, σ => (i.eval σ).toNat < env.len b ∧ R (env.addr b (i.eval σ)) ∧
      Q (σ.set .w32 v (σ.mem (env.addr b (i.eval σ))))
  | .store b i a, Q, σ => (i.eval σ).toNat < env.len b ∧ W (env.addr b (i.eval σ)) ∧
      Q {σ with mem := update σ.mem (env.addr b (i.eval σ)) (a.eval σ)}
  | .ifThen _ c a b t, Q, σ =>
      (c.eval (a.eval σ) (b.eval σ) = true → wp env R W t Q σ) ∧
      (c.eval (a.eval σ) (b.eval σ) = false → Q σ)
  | .ifElse _ c a b t e, Q, σ =>
      (c.eval (a.eval σ) (b.eval σ) = true → wp env R W t Q σ) ∧
      (c.eval (a.eval σ) (b.eval σ) = false → wp env R W e Q σ)
  | .loop .., _, _ => False

theorem Triple.wp_sound {env : BufEnv} {R W : Addr → Prop} (s : Stmt) :
    ∀ Q : State → Prop, Triple env R W (wp env R W s Q) s Q := by
  induction s with
  | skip => exact fun Q => Triple.skip
  | seq s t ihs iht => exact fun Q => Triple.seq (ihs _) (iht Q)
  | decl => exact fun Q => Triple.decl
  | assign => exact fun Q => Triple.assign
  | bin => exact fun Q => Triple.bin
  | shift => exact fun Q => Triple.shift
  | widen => exact fun Q => Triple.widen
  | narrow => exact fun Q => Triple.narrow
  | load => exact fun Q => Triple.load
  | store => exact fun Q => Triple.store
  | ifThen _ _ _ _ _ ih =>
    exact fun Q => Triple.ifThen (.pre (fun σ h => h.1.1 h.2) (ih Q)) (fun σ h hc => h.2 hc)
  | ifElse _ _ _ _ _ _ iht ihe =>
    exact fun Q => Triple.ifElse (.pre (fun σ h => h.1.1 h.2) (iht Q))
      (.pre (fun σ h => h.1.2 h.2) (ihe Q))
  | loop => exact fun Q σ h => h.elim

/-- A loop-free block from an explicit precondition. -/
theorem Triple.block {env : BufEnv} {R W : Addr → Prop} {P Q : State → Prop} {s : Stmt}
    (h : ∀ σ, P σ → wp env R W s Q σ) : Triple env R W P s Q :=
  .pre h (Triple.wp_sound s Q)

/-- What is left of `s₁ ;; s₂ ;; …` after its first `k` statements. -/
def dropStmts : Nat → Stmt → Stmt
  | k+1, .seq _ t => dropStmts k t
  | _, s => s

/-- Weakest precondition of the first `k` statements of `s₁ ;; s₂ ;; …`
    for the rest to start in `M`. -/
def wpPre (env : BufEnv) (R W : Addr → Prop) : Nat → Stmt → (State → Prop) → State → Prop
  | k+1, .seq s t, M, σ => wp env R W s (wpPre env R W k t M) σ
  | _, _, M, σ => M σ

/-- Run the first `k` statements of a sequence as loop-free code, then the
    rest from `M`. -/
theorem Triple.peel {env : BufEnv} {R W : Addr → Prop} {P M Q : State → Prop} (k : Nat)
    {s : Stmt} (hp : ∀ σ, P σ → wpPre env R W k s M σ)
    (h : Triple env R W M (dropStmts k s) Q) : Triple env R W P s Q := by
  refine .pre hp ?_
  clear hp
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    cases s with
    | seq s t => exact Triple.seq (Triple.wp_sound s _) (ih h)
    | _ => exact h

/-! ### Symbolic execution

Rewrite rules for executing a block with `simp only`: the model's loops,
variable lookups and shift counts. -/

theorem loop_zero {σ : Type} (f : Nat → σ → σ) (lo : Nat) (st : σ) :
    Arith.Mont.loop f lo 0 st = st := rfl
theorem loop_succ {σ : Type} (f : Nat → σ → σ) (lo k : Nat) (st : σ) :
    Arith.Mont.loop f lo (k + 1) st = f (lo + k) (Arith.Mont.loop f lo k st) := rfl

/-- Looking up a variable after an assignment. Stated for variable maps
    only, so that it does not unfold stores to memory. -/
theorem var_update {β : Type} (f : Nat → β) (k j : Nat) (v : β) :
    update f k v j = if j = k then v else f j := rfl

theorem toNat_1 : (1 : U32).toNat = 1 := rfl
theorem toNat_31 : (31 : U32).toNat = 31 := rfl
theorem toNat_32 : (32 : U32).toNat = 32 := rfl
theorem toNat_63 : (63 : U32).toNat = 63 := rfl

end Kern.Mont
