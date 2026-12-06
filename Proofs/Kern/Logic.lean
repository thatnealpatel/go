import Proofs.Kern.Sem

/-! A footprint logic for kernel bodies.

`Triple env R W P s Q` says that from every state satisfying `P` the
statement runs to completion without a bounds fault, loads only cells in
`R`, stores only cells in `W`, and ends in a state satisfying `Q`. The
rules below are the reusable way to establish a kernel's result and
footprint together; `Kernel.launch` consumes exactly this shape. Each
primitive rule is a weakest precondition; loads and stores require the
index in bounds and the cell in the footprint. -/
namespace Kern

def Triple (env : BufEnv) (R W : Addr → Prop) (P : State → Prop) (s : Stmt)
    (Q : State → Prop) : Prop :=
  ∀ σ, P σ → ∃ tr σ', Runs env s σ tr σ' ∧ Within R W tr ∧ Q σ'

namespace Triple
variable {env : BufEnv} {R W : Addr → Prop} {P Q M : State → Prop}

theorem conseq {P' Q' : State → Prop} {s : Stmt} (hp : ∀ σ, P' σ → P σ)
    (h : Triple env R W P s Q) (hq : ∀ σ, Q σ → Q' σ) : Triple env R W P' s Q' := by
  intro σ hσ
  obtain ⟨tr, σ', hr, hw, hq'⟩ := h σ (hp σ hσ)
  exact ⟨tr, σ', hr, hw, hq σ' hq'⟩

theorem pre {P' : State → Prop} {s : Stmt} (hp : ∀ σ, P' σ → P σ)
    (h : Triple env R W P s Q) : Triple env R W P' s Q :=
  conseq hp h (fun _ hq => hq)

theorem post {Q' : State → Prop} {s : Stmt} (h : Triple env R W P s Q)
    (hq : ∀ σ, Q σ → Q' σ) : Triple env R W P s Q' :=
  conseq (fun _ hp => hp) h hq

/-- A larger footprint is still a footprint. -/
theorem mono {R' W' : Addr → Prop} {s : Stmt} (h : Triple env R W P s Q)
    (hr : ∀ a, R a → R' a) (hw : ∀ a, W a → W' a) : Triple env R' W' P s Q := by
  intro σ hσ
  obtain ⟨tr, σ', hrun, hin, hq⟩ := h σ hσ
  exact ⟨tr, σ', hrun, hin.mono hr hw, hq⟩

theorem skip : Triple env R W P .skip P := fun σ h => ⟨[], σ, .skip, .nil, h⟩

theorem seq {s t : Stmt} (h₁ : Triple env R W P s M) (h₂ : Triple env R W M t Q) :
    Triple env R W P (.seq s t) Q := by
  intro σ hσ
  obtain ⟨tr₁, σ₁, hr₁, hw₁, hm⟩ := h₁ σ hσ
  obtain ⟨tr₂, σ₂, hr₂, hw₂, hq⟩ := h₂ σ₁ hm
  exact ⟨tr₁ ++ tr₂, σ₂, .seq hr₁ hr₂, hw₁.append hw₂, hq⟩

theorem decl {w : Width} {v : Nat} {n : Val w} :
    Triple env R W (fun σ => Q (σ.set w v n)) (.decl w v n) Q :=
  fun _ h => ⟨[], _, .decl, .nil, h⟩

theorem assign {w : Width} {v : Nat} {a : Opd w} :
    Triple env R W (fun σ => Q (σ.set w v (a.eval σ))) (.assign w v a) Q :=
  fun _ h => ⟨[], _, .assign, .nil, h⟩

theorem bin {w : Width} {v : Nat} {op : BinOp} {a b : Opd w} :
    Triple env R W (fun σ => Q (σ.set w v (op.eval (a.eval σ) (b.eval σ)))) (.bin w v op a b) Q :=
  fun _ h => ⟨[], _, .bin, .nil, h⟩

theorem shift {w : Width} {v : Nat} {op : ShiftOp} {a : Opd w} {c : U32} :
    Triple env R W (fun σ => Q (σ.set w v (op.eval (a.eval σ) c.toNat))) (.shift w v op a c) Q :=
  fun _ h => ⟨[], _, .shift, .nil, h⟩

theorem widen {v : Nat} {a : Opd .w32} :
    Triple env R W (fun σ => Q (σ.set .w64 v ((a.eval σ).setWidth 64))) (.widen v a) Q :=
  fun _ h => ⟨[], _, .widen, .nil, h⟩

theorem narrow {v : Nat} {a : Opd .w64} :
    Triple env R W (fun σ => Q (σ.set .w32 v ((a.eval σ).setWidth 32))) (.narrow v a) Q :=
  fun _ h => ⟨[], _, .narrow, .nil, h⟩

/-- A load needs its index in bounds and its cell in the read footprint. -/
theorem load {v b : Nat} {i : Opd .w32} :
    Triple env R W (fun σ => (i.eval σ).toNat < env.len b ∧ R (env.addr b (i.eval σ)) ∧
      Q (σ.set .w32 v (σ.mem (env.addr b (i.eval σ))))) (.load v b i) Q :=
  fun _ ⟨hi, hr, hq⟩ => ⟨_, _, .load hi, .read hr, hq⟩

/-- A store needs its index in bounds and its cell in the write footprint. -/
theorem store {b : Nat} {i a : Opd .w32} :
    Triple env R W (fun σ => (i.eval σ).toNat < env.len b ∧ W (env.addr b (i.eval σ)) ∧
      Q {σ with mem := update σ.mem (env.addr b (i.eval σ)) (a.eval σ)}) (.store b i a) Q :=
  fun _ ⟨hi, hw, hq⟩ => ⟨_, _, .store hi, .write hw, hq⟩

theorem ifThen {w : Width} {c : Cmp} {a b : Opd w} {t : Stmt}
    (ht : Triple env R W (fun σ => P σ ∧ c.eval (a.eval σ) (b.eval σ) = true) t Q)
    (hf : ∀ σ, P σ → c.eval (a.eval σ) (b.eval σ) = false → Q σ) :
    Triple env R W P (.ifThen w c a b t) Q := by
  intro σ hσ
  cases hc : c.eval (a.eval σ) (b.eval σ) with
  | true =>
    obtain ⟨tr, σ', hr, hw, hq⟩ := ht σ ⟨hσ, hc⟩
    exact ⟨tr, σ', .ifTrue hc hr, hw, hq⟩
  | false => exact ⟨[], σ, .ifFalse hc, .nil, hf σ hσ hc⟩

theorem ifElse {w : Width} {c : Cmp} {a b : Opd w} {t e : Stmt}
    (ht : Triple env R W (fun σ => P σ ∧ c.eval (a.eval σ) (b.eval σ) = true) t Q)
    (he : Triple env R W (fun σ => P σ ∧ c.eval (a.eval σ) (b.eval σ) = false) e Q) :
    Triple env R W P (.ifElse w c a b t e) Q := by
  intro σ hσ
  cases hc : c.eval (a.eval σ) (b.eval σ) with
  | true =>
    obtain ⟨tr, σ', hr, hw, hq⟩ := ht σ ⟨hσ, hc⟩
    exact ⟨tr, σ', .elseTrue hc hr, hw, hq⟩
  | false =>
    obtain ⟨tr, σ', hr, hw, hq⟩ := he σ ⟨hσ, hc⟩
    exact ⟨tr, σ', .elseFalse hc hr, hw, hq⟩

/-- Total correctness of `for i := a; i < b; i++ { body }` from an
    invariant `I` at the test and a measure `μ` that every iteration
    decreases. The body may assign the loop variable and the bound. -/
theorem loop {i : Nat} {a b : Opd .w32} {body : Stmt} (I : State → Prop) (μ : State → Nat)
    (hinit : ∀ σ, P σ → I (σ.set .w32 i (a.eval σ)))
    (hbody : ∀ k, Triple env R W
      (fun σ => I σ ∧ (σ.v32 i).toNat < (b.eval σ).toNat ∧ μ σ = k) body
      (fun σ => I (σ.set .w32 i (σ.v32 i + 1)) ∧ μ (σ.set .w32 i (σ.v32 i + 1)) < k))
    (hexit : ∀ σ, I σ → ¬ (σ.v32 i).toNat < (b.eval σ).toNat → Q σ) :
    Triple env R W P (.loop i a b body) Q := by
  have iter : ∀ k σ, I σ → μ σ = k →
      ∃ tr σ', Exec env .iter (.loop i a b body) σ tr σ' ∧ Within R W tr ∧ Q σ' := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro σ hI hμ
      by_cases hc : (σ.v32 i).toNat < (b.eval σ).toNat
      · obtain ⟨tr₁, σ₁, hr₁, hw₁, hI₁, hlt⟩ := hbody k σ ⟨hI, hc, hμ⟩
        obtain ⟨tr₂, σ₂, hr₂, hw₂, hq⟩ := ih _ hlt _ hI₁ rfl
        exact ⟨tr₁ ++ tr₂, σ₂, .loopStep hc hr₁ hr₂, hw₁.append hw₂, hq⟩
      · exact ⟨[], σ, .loopDone hc, .nil, hexit σ hI hc⟩
  intro σ hσ
  obtain ⟨tr, σ', hr, hw, hq⟩ := iter _ _ (hinit σ hσ) rfl
  exact ⟨tr, σ', .loopInit hr, hw, hq⟩

/-- A counted loop whose iterations keep the bound at `n` and advance the
    loop variable by one: `J j` describes the state at the test when the
    loop variable is `j`. The loop runs the body for `j` from the start
    value up to `n - 1`. -/
theorem count {i : Nat} {a b : Opd .w32} {body : Stmt} (J : Nat → State → Prop) (n : Nat)
    (hinit : ∀ σ, P σ → J (a.eval σ).toNat (σ.set .w32 i (a.eval σ)))
    (hvar : ∀ j σ, J j σ → (σ.v32 i).toNat = j ∧ (b.eval σ).toNat = n)
    (hbody : ∀ j, j < n →
      Triple env R W (J j) body (fun σ => J (j+1) (σ.set .w32 i (σ.v32 i + 1))))
    (hexit : ∀ j σ, J j σ → n ≤ j → Q σ) :
    Triple env R W P (.loop i a b body) Q := by
  refine loop (fun σ => ∃ j, J j σ) (fun σ => n - (σ.v32 i).toNat)
    (fun σ hσ => ⟨_, hinit σ hσ⟩) (fun k => ?_) (fun σ ⟨j, hj⟩ hc => ?_)
  · intro σ ⟨⟨j, hj⟩, hc, hk⟩
    have hk : n - (σ.v32 i).toNat = k := hk
    obtain ⟨hi, hb⟩ := hvar j σ hj
    obtain ⟨tr, σ', hr, hw, hj'⟩ := hbody j (by omega) σ hj
    refine ⟨tr, σ', hr, hw, ⟨j+1, hj'⟩, ?_⟩
    have := (hvar (j+1) _ hj').1
    show n - ((σ'.set .w32 i (σ'.v32 i + 1)).v32 i).toNat < k
    omega
  · obtain ⟨hi, hb⟩ := hvar j σ hj
    exact hexit j σ hj (by omega)

end Triple

end Kern
