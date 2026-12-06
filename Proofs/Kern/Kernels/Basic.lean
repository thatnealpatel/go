import Proofs.Kern.Parallel
import Proofs.Kern.Compile
import Proofs.Arith.Mul.Summary

/-! Shared tools for the per-kernel end-to-end proofs.

* `Wp` is `Triple` at one state. Its rules are the rules of `Logic.lean`
  read as rewrite rules, so that `simp only` executes straight-line code of
  the real syntax tree symbolically and stops at a loop, which is handled
  by `Wp.count` (`Triple.count`) with an explicit invariant.
* `buf env m b` views the cells of buffer `b` in the byte-addressed memory
  `m` as a buffer `Nat → BitVec 32` of the arithmetic models in
  `Proofs/Arith/Mul`. -/
namespace Kern

/-- From `σ` the statement runs to completion without a bounds fault,
    loads only cells in `R`, stores only cells in `W`, and ends in a state
    satisfying `Q`. -/
def Wp (env : BufEnv) (R W : Addr → Prop) (s : Stmt) (Q : State → Prop) (σ : State) : Prop :=
  ∃ tr σ', Runs env s σ tr σ' ∧ Within R W tr ∧ Q σ'

/-- `Triple` is `Wp` from every state of the precondition. -/
theorem Triple.of_wp {env : BufEnv} {R W : Addr → Prop} {P Q : State → Prop} {s : Stmt}
    (h : ∀ σ, P σ → Wp env R W s Q σ) : Triple env R W P s Q := h

namespace Wp
variable {env : BufEnv} {R W : Addr → Prop} {Q : State → Prop} {σ : State}

theorem of_triple {P : State → Prop} {s : Stmt} (h : Triple env R W P s Q) (hp : P σ) :
    Wp env R W s Q σ := h σ hp

theorem mono {Q' : State → Prop} {s : Stmt} (h : Wp env R W s Q σ) (hq : ∀ σ, Q σ → Q' σ) :
    Wp env R W s Q' σ :=
  of_triple (Triple.post (P := (· = σ)) (fun _ e => e ▸ h) hq) rfl

theorem skip_iff : Wp env R W .skip Q σ ↔ Q σ :=
  ⟨fun ⟨_, _, hr, _, hq⟩ => by cases hr; exact hq, fun h => of_triple Triple.skip h⟩

theorem seq_iff {s t : Stmt} :
    Wp env R W (.seq s t) Q σ ↔ Wp env R W s (Wp env R W t Q) σ := by
  constructor
  · intro ⟨_, _, hr, hw, hq⟩
    cases hr with
    | seq h₁ h₂ =>
      obtain ⟨hw₁, hw₂⟩ := hw.of_append
      exact ⟨_, _, h₁, hw₁, _, _, h₂, hw₂, hq⟩
  · intro h
    exact of_triple (Triple.seq (P := (· = σ)) (fun _ e => e ▸ h) (fun _ h => h)) rfl

theorem decl_iff {w : Width} {v : Nat} {n : Val w} :
    Wp env R W (.decl w v n) Q σ ↔ Q (σ.set w v n) :=
  ⟨fun ⟨_, _, hr, _, hq⟩ => by cases hr; exact hq, fun h => of_triple Triple.decl h⟩

theorem assign_iff {w : Width} {v : Nat} {a : Opd w} :
    Wp env R W (.assign w v a) Q σ ↔ Q (σ.set w v (a.eval σ)) :=
  ⟨fun ⟨_, _, hr, _, hq⟩ => by cases hr; exact hq, fun h => of_triple Triple.assign h⟩

theorem bin_iff {w : Width} {v : Nat} {op : BinOp} {a b : Opd w} :
    Wp env R W (.bin w v op a b) Q σ ↔ Q (σ.set w v (op.eval (a.eval σ) (b.eval σ))) :=
  ⟨fun ⟨_, _, hr, _, hq⟩ => by cases hr; exact hq, fun h => of_triple Triple.bin h⟩

theorem shift_iff {w : Width} {v : Nat} {op : ShiftOp} {a : Opd w} {c : U32} :
    Wp env R W (.shift w v op a c) Q σ ↔ Q (σ.set w v (op.eval (a.eval σ) c.toNat)) :=
  ⟨fun ⟨_, _, hr, _, hq⟩ => by cases hr; exact hq, fun h => of_triple Triple.shift h⟩

theorem widen_iff {v : Nat} {a : Opd .w32} :
    Wp env R W (.widen v a) Q σ ↔ Q (σ.set .w64 v ((a.eval σ).setWidth 64)) :=
  ⟨fun ⟨_, _, hr, _, hq⟩ => by cases hr; exact hq, fun h => of_triple Triple.widen h⟩

theorem narrow_iff {v : Nat} {a : Opd .w64} :
    Wp env R W (.narrow v a) Q σ ↔ Q (σ.set .w32 v ((a.eval σ).setWidth 32)) :=
  ⟨fun ⟨_, _, hr, _, hq⟩ => by cases hr; exact hq, fun h => of_triple Triple.narrow h⟩

/-- A load: index in bounds, cell in the read footprint. -/
theorem load_iff {v b : Nat} {i : Opd .w32} :
    Wp env R W (.load v b i) Q σ ↔ (i.eval σ).toNat < env.len b ∧ R (env.addr b (i.eval σ)) ∧
      Q (σ.set .w32 v (σ.mem (env.addr b (i.eval σ)))) := by
  constructor
  · intro ⟨_, _, hr, hw, hq⟩
    cases hr with
    | load hi => exact ⟨hi, hw _ (List.mem_singleton.mpr rfl), hq⟩
  · exact fun h => of_triple Triple.load h

/-- A store: index in bounds, cell in the write footprint. -/
theorem store_iff {b : Nat} {i a : Opd .w32} :
    Wp env R W (.store b i a) Q σ ↔ (i.eval σ).toNat < env.len b ∧ W (env.addr b (i.eval σ)) ∧
      Q {σ with mem := update σ.mem (env.addr b (i.eval σ)) (a.eval σ)} := by
  constructor
  · intro ⟨_, _, hr, hw, hq⟩
    cases hr with
    | store hi => exact ⟨hi, hw _ (List.mem_singleton.mpr rfl), hq⟩
  · exact fun h => of_triple Triple.store h

theorem ifThen_iff {w : Width} {c : Cmp} {a b : Opd w} {t : Stmt} :
    Wp env R W (.ifThen w c a b t) Q σ ↔
      (c.eval (a.eval σ) (b.eval σ) = true → Wp env R W t Q σ) ∧
      (c.eval (a.eval σ) (b.eval σ) = false → Q σ) := by
  constructor
  · intro ⟨_, _, hr, hw, hq⟩
    cases hr with
    | ifTrue hc ht => exact ⟨fun _ => ⟨_, _, ht, hw, hq⟩, fun h => by rw [hc] at h; cases h⟩
    | ifFalse hc => exact ⟨fun h => (by rw [hc] at h; cases h), fun _ => hq⟩
  · intro ⟨ht, hf⟩
    exact of_triple (Triple.ifThen (P := (· = σ)) (fun _ ⟨e, hc⟩ => e ▸ ht (e ▸ hc))
      (fun _ e hc => e ▸ hf (e ▸ hc))) rfl

/-- A counted loop, by `Triple.count`: `J j` describes the state at the
    test when the loop variable is `j`, and the bound stays at `n`. -/
theorem count {i : Nat} {a b : Opd .w32} {body : Stmt} (J : Nat → State → Prop) (n : Nat)
    (hinit : J (a.eval σ).toNat (σ.set .w32 i (a.eval σ)))
    (hvar : ∀ j σ, J j σ → (σ.v32 i).toNat = j ∧ (b.eval σ).toNat = n)
    (hbody : ∀ j, j < n → ∀ σ, J j σ →
      Wp env R W body (fun σ => J (j+1) (σ.set .w32 i (σ.v32 i + 1))) σ)
    (hexit : ∀ j σ, J j σ → n ≤ j → Q σ) : Wp env R W (.loop i a b body) Q σ :=
  of_triple (Triple.count (P := (· = σ)) J n (fun _ e => e ▸ hinit) hvar hbody hexit) rfl

end Wp

/-- Symbolic execution of straight-line code: rewrite `Wp` of a sequence of
    assignments, loads and stores into the bounds and footprint conditions
    of its loads and stores and the postcondition of the final state, with
    variable lookups resolved. Stops at `if` and `for`. Extra simp lemmas
    (facts about the start state, variable names) go in the brackets. -/
syntax "kexec" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| kexec) => `(tactic| kexec [])
  | `(tactic| kexec [$ls,*]) => `(tactic| simp only [Wp.seq_iff, Wp.skip_iff, Wp.decl_iff,
      Wp.assign_iff, Wp.bin_iff, Wp.shift_iff, Wp.widen_iff, Wp.narrow_iff, Wp.load_iff,
      Wp.store_iff, Opd.eval_var32, Opd.eval_var64, Opd.eval_lit, State.set32_v32,
      State.set32_v64, State.set64_v32, State.set64_v64, State.set_mem, update_apply,
      BinOp.eval, ShiftOp.eval, Cmp.eval, Nat.reduceEqDiff, BitVec.reduceToNat, ↓reduceIte,
      decide_eq_true_eq, decide_eq_false_iff_not, true_and, and_true, and_self, implies_true,
      $ls,*])

/-! ### Buffers of the arithmetic models -/

open Arith.Mul (Buf)

/-- The cells of buffer `b` of the memory `m`, by cell index: the buffer
    that the models of `Proofs/Arith/Mul` take. Cell `n` is the one at
    `base b + 4*n` for `n < 2^32`, which covers every `uint32` index. -/
def buf (env : BufEnv) (m : Memory) (b : Nat) : Buf :=
  fun n => m (env.addr b (BitVec.ofNat 32 n))

theorem buf_toNat (env : BufEnv) (m : Memory) (b : Nat) (i : U32) :
    buf env m b i.toNat = m (env.addr b i) := by
  simp [buf]

/-- Where the cell is: index `n` in bounds of a valid buffer and below `2^32`
    is the cell at byte address `base b + 4*n`. Every cell index in the
    theorems of this directory is of this kind. -/
theorem buf_addr {env : BufEnv} {nb b : Nat} (valid : env.Valid nb) (hb : b < nb) {n : Nat}
    (hn : n < env.len b) (h32 : n < 2^32) :
    (env.addr b (BitVec.ofNat 32 n)).toNat = (env.base b).toNat + 4 * n := by
  have e : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h32
  rw [env.addr_toNat valid hb (by rw [e]; exact hn), e]

/-- Buffers with the same base address, also of two kernels, are the same
    cells. -/
theorem buf_base {env env' : BufEnv} {b b' : Nat} (h : env.base b = env'.base b') (m : Memory) :
    buf env m b = buf env' m b' := by
  funext n; simp [buf, BufEnv.addr, h]

/-- A cell index below `2^32` as a `uint32`. -/
theorem toNat_ofNat_lt {n : Nat} (h : n < 2^32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem eq_ofNat {i : U32} {n : Nat} (h : i.toNat = n) : i = BitVec.ofNat 32 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `m'` is the memory `m` after a thread that stores only inside `W`, all
    of it in buffer `b`: the cells of `b` hold the model buffer `f`, and
    every cell outside `W` is unchanged. -/
structure Result (env : BufEnv) (b : Nat) (W : Addr → Prop) (m : Memory) (f : Buf)
    (m' : Memory) : Prop where
  cells : ∀ i : U32, i.toNat < env.len b → m' (env.addr b i) = f i.toNat
  frame : ∀ a, ¬ W a → m' a = m a

/-- Before any store the buffer is the view of `m`. -/
theorem Result.init (env : BufEnv) (b : Nat) (W : Addr → Prop) (m : Memory) :
    Result env b W m (buf env m b) m :=
  ⟨fun i _ => (buf_toNat env m b i).symm, fun _ _ => rfl⟩

/-- A store to an in-bounds cell of a valid buffer, inside `W`, is the
    model's `store` at that index. -/
theorem Result.store {env : BufEnv} {nb b : Nat} {W : Addr → Prop} {m m' : Memory} {f : Buf}
    (h : Result env b W m f m') (valid : env.Valid nb) (hb : b < nb) {k : U32}
    (hk : k.toNat < env.len b) (hw : W (env.addr b k)) (w : U32) :
    Result env b W m (Arith.Mul.store f k.toNat w) (update m' (env.addr b k) w) := by
  refine ⟨fun i hi => ?_, fun a ha => ?_⟩
  · by_cases e : i = k
    · subst e; rw [update_same, Arith.Mul.store_same]
    · rw [update_other _ _ _ _ (fun h => e (env.addr_inj valid hb hi hk h)),
        Arith.Mul.store_other _ _ _ (fun h => e (BitVec.eq_of_toNat_eq h))]
      exact h.cells i hi
  · have hne : a ≠ env.addr b k := fun e => ha (e ▸ hw)
    rw [update_other _ _ _ _ hne]
    exact h.frame a ha

/-- No in-bounds cell of buffer `b` is an in-bounds cell of buffer `c`. -/
def BufEnv.Apart (env : BufEnv) (b c : Nat) : Prop :=
  ∀ i j : U32, i.toNat < env.len b → j.toNat < env.len c → env.addr b i ≠ env.addr c j

/-- Valid buffers with disjoint address ranges are apart. -/
theorem BufEnv.Apart.of_ranges {env : BufEnv} {nb b c : Nat} (valid : env.Valid nb)
    (hb : b < nb) (hc : c < nb)
    (h : (env.base b).toNat + 4 * env.len b ≤ (env.base c).toNat ∨
      (env.base c).toNat + 4 * env.len c ≤ (env.base b).toNat) : env.Apart b c := by
  intro i j hi hj e
  have := congrArg BitVec.toNat e
  rw [env.addr_toNat valid hb hi, env.addr_toNat valid hc hj] at this
  omega

/-- `cells` reads only the `n` cells from `base`. -/
theorem cells_congr {z z' : Buf} {base n : Nat} (h : ∀ i, i < n → z (base + i) = z' (base + i)) :
    Arith.Mul.cells z base n = Arith.Mul.cells z' base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Arith.Mul.cells, Arith.Mul.cells, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

/-- Three cells, least significant first, as a number. -/
theorem decode_cells3 (c : Buf) (b : Nat) :
    Arith.Mul.decode (Arith.Mul.cells c b 3) =
      (c b).toNat + 2^32 * (c (b + 1)).toNat + 2^64 * (c (b + 2)).toNat := by
  show Arith.Mul.decode [c (b + 0), c (b + 1), c (b + 2)] = _
  simp only [Arith.Mul.decode, Nat.add_zero]
  omega

/-- The threads of a launch have pairwise different coordinates `(tx, ty)`. -/
def Distinct (cfg : Nat → Ptx.Config) (N : Nat) : Prop :=
  ∀ i j, i < N → j < N → i ≠ j → ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty)

/-- A launch whose interleavings are bounded and never stuck has a complete
    interleaving. -/
theorem exists_complete {τ : Type} {S : Nat → System τ} {N : Nat} {L₀ : Launch τ}
    {done : Launch τ → Prop} {bound : Nat}
    (h : ∀ {n : Nat} {L : Launch τ}, LSteps S N n L₀ L →
      n ≤ bound ∧ (done L ∨ ∃ L', LStep S N L L')) :
    ∃ n L, LSteps S N n L₀ L ∧ done L := by
  have key : ∀ k n L, LSteps S N n L₀ L → bound - n ≤ k →
      ∃ n' L', LSteps S N n' L₀ L' ∧ done L' := by
    intro k
    induction k with
    | zero =>
      intro n L hs hk
      obtain ⟨hn, hd | ⟨L', hstep⟩⟩ := h hs
      · exact ⟨n, L, hs, hd⟩
      · have := (h (hs.trans (.step hstep .refl))).1
        omega
    | succ k ih =>
      intro n L hs hk
      obtain ⟨hn, hd | ⟨L', hstep⟩⟩ := h hs
      · exact ⟨n, L, hs, hd⟩
      · exact ih (n + 1) L' (hs.trans (.step hstep .refl)) (by omega)
  exact key bound 0 L₀ .refl (by omega)

end Kern
