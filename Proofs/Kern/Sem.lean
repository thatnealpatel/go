import Proofs.Kern.Source

/-! Meaning of one thread of a kernel, independent of any target.

A thread owns its variables and shares a memory of u32 cells. A buffer is a
base address and a length in cells; element `i` is the cell at
`base + 4*i`, and indexing outside `0 ≤ i < len` is Go's bounds-check
fault. Arithmetic is Go's wrapping arithmetic on `uint32` and `uint64`. -/
namespace Kern

/-- The launch's buffers: where each `[]uint32` parameter points and its length. -/
structure BufEnv where
  base : Nat → Addr
  len : Nat → Nat

/-- Byte address of element `i` of buffer `b` (64-bit address arithmetic). -/
def BufEnv.addr (env : BufEnv) (b : Nat) (i : U32) : Addr :=
  env.base b + BitVec.ofNat 64 (4 * i.toNat)

/-- The buffers `0 .. nb-1` are 4-aligned and do not wrap the address
    space. Then distinct in-bounds elements of one buffer are distinct
    cells (`addr_inj`), and every access is naturally aligned, which the
    cell model of `Memory` and PTX's `ld`/`st` both need. Semantic
    preservation itself does not use this; footprint reasoning does. -/
structure BufEnv.Valid (env : BufEnv) (nb : Nat) : Prop where
  aligned : ∀ b, b < nb → (env.base b).toNat % 4 = 0
  fits : ∀ b, b < nb → (env.base b).toNat + 4 * env.len b ≤ 2^64

theorem BufEnv.addr_toNat {env : BufEnv} {nb b : Nat} (valid : env.Valid nb) (hb : b < nb)
    {i : U32} (hi : i.toNat < env.len b) :
    (env.addr b i).toNat = (env.base b).toNat + 4 * i.toNat := by
  have hf := valid.fits b hb
  have h1 : 4 * i.toNat < 2^64 := by omega
  simp only [BufEnv.addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- In-bounds elements of one valid buffer are distinct cells. -/
theorem BufEnv.addr_inj {env : BufEnv} {nb b : Nat} (valid : env.Valid nb) (hb : b < nb)
    {i j : U32} (hi : i.toNat < env.len b) (hj : j.toNat < env.len b)
    (h : env.addr b i = env.addr b j) : i = j := by
  have := congrArg BitVec.toNat h
  rw [addr_toNat valid hb hi, addr_toNat valid hb hj] at this
  exact BitVec.eq_of_toNat_eq (by omega)

/-- One thread's variables and the shared memory. -/
structure State where
  v32 : Nat → U32
  v64 : Nat → U64
  mem : Memory

def State.get (σ : State) : (w : Width) → Nat → Val w
  | .w32 => σ.v32
  | .w64 => σ.v64

def State.set (σ : State) : (w : Width) → Nat → Val w → State
  | .w32, v, x => {σ with v32 := update σ.v32 v x}
  | .w64, v, x => {σ with v64 := update σ.v64 v x}

@[simp] theorem State.set_mem (σ : State) (w : Width) (v : Nat) (x : Val w) :
    (σ.set w v x).mem = σ.mem := by cases w <;> rfl
@[simp] theorem State.set32_v32 (σ : State) (v : Nat) (x : U32) :
    (σ.set .w32 v x).v32 = update σ.v32 v x := rfl
@[simp] theorem State.set32_v64 (σ : State) (v : Nat) (x : U32) :
    (σ.set .w32 v x).v64 = σ.v64 := rfl
@[simp] theorem State.set64_v32 (σ : State) (v : Nat) (x : U64) :
    (σ.set .w64 v x).v32 = σ.v32 := rfl
@[simp] theorem State.set64_v64 (σ : State) (v : Nat) (x : U64) :
    (σ.set .w64 v x).v64 = update σ.v64 v x := rfl

def Opd.eval (σ : State) : {w : Width} → Opd w → Val w
  | w, .var v => σ.get w v
  | _, .lit n => n

@[simp] theorem Opd.eval_var32 (σ : State) (v : Nat) :
    (Opd.var v : Opd .w32).eval σ = σ.v32 v := rfl
@[simp] theorem Opd.eval_var64 (σ : State) (v : Nat) :
    (Opd.var v : Opd .w64).eval σ = σ.v64 v := rfl
@[simp] theorem Opd.eval_lit (σ : State) {w : Width} (n : Val w) :
    (Opd.lit n).eval σ = n := rfl

def BinOp.eval : BinOp → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

/-- Go shifts of an unsigned value by a constant: zero fill, and zero once
    the count reaches the width. -/
def ShiftOp.eval : ShiftOp → BitVec n → Nat → BitVec n
  | .shl, a, c => a <<< c
  | .shr, a, c => a >>> c

/-- Unsigned comparison. -/
def Cmp.eval : Cmp → BitVec n → BitVec n → Bool
  | .lt, a, b => decide (a.toNat < b.toNat)
  | .le, a, b => decide (a.toNat ≤ b.toNat)
  | .gt, a, b => decide (b.toNat < a.toNat)
  | .ge, a, b => decide (b.toNat ≤ a.toNat)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)

/-- `run` executes a statement. `iter` executes a `for` statement from its
    condition, after the loop variable has been initialized. -/
inductive Phase | run | iter

/-- `Exec env ph s σ tr σ'`: from `σ` the statement terminates without a
    bounds fault in `σ'`, having loaded and stored the cells of `tr` in
    order. There is no derivation for a faulting or diverging run. -/
inductive Exec (env : BufEnv) : Phase → Stmt → State → Trace → State → Prop
  | skip {σ} : Exec env .run .skip σ [] σ
  | seq {s t σ σ₁ σ₂ tr₁ tr₂} :
    Exec env .run s σ tr₁ σ₁ → Exec env .run t σ₁ tr₂ σ₂ →
    Exec env .run (.seq s t) σ (tr₁ ++ tr₂) σ₂
  | decl {w v n σ} : Exec env .run (.decl w v n) σ [] (σ.set w v n)
  | assign {w v a σ} : Exec env .run (.assign w v a) σ [] (σ.set w v (a.eval σ))
  | bin {w v op a b σ} :
    Exec env .run (.bin w v op a b) σ [] (σ.set w v (op.eval (a.eval σ) (b.eval σ)))
  | shift {w v op a c σ} :
    Exec env .run (.shift w v op a c) σ [] (σ.set w v (op.eval (a.eval σ) c.toNat))
  | widen {v a σ} :
    Exec env .run (.widen v a) σ [] (σ.set .w64 v ((a.eval σ).setWidth 64))
  | narrow {v a σ} :
    Exec env .run (.narrow v a) σ [] (σ.set .w32 v ((a.eval σ).setWidth 32))
  | load {v b i σ} : (i.eval σ).toNat < env.len b →
    Exec env .run (.load v b i) σ [.read (env.addr b (i.eval σ))]
      (σ.set .w32 v (σ.mem (env.addr b (i.eval σ))))
  | store {b i a σ} : (i.eval σ).toNat < env.len b →
    Exec env .run (.store b i a) σ [.write (env.addr b (i.eval σ))]
      {σ with mem := update σ.mem (env.addr b (i.eval σ)) (a.eval σ)}
  | ifTrue {w c a b t σ tr σ'} : c.eval (a.eval σ) (b.eval σ) = true →
    Exec env .run t σ tr σ' → Exec env .run (.ifThen w c a b t) σ tr σ'
  | ifFalse {w c a b t σ} : c.eval (a.eval σ) (b.eval σ) = false →
    Exec env .run (.ifThen w c a b t) σ [] σ
  | elseTrue {w c a b t e σ tr σ'} : c.eval (a.eval σ) (b.eval σ) = true →
    Exec env .run t σ tr σ' → Exec env .run (.ifElse w c a b t e) σ tr σ'
  | elseFalse {w c a b t e σ tr σ'} : c.eval (a.eval σ) (b.eval σ) = false →
    Exec env .run e σ tr σ' → Exec env .run (.ifElse w c a b t e) σ tr σ'
  | loopInit {i a b body σ tr σ'} :
    Exec env .iter (.loop i a b body) (σ.set .w32 i (a.eval σ)) tr σ' →
    Exec env .run (.loop i a b body) σ tr σ'
  | loopDone {i a b body σ} : ¬ (σ.v32 i).toNat < (b.eval σ).toNat →
    Exec env .iter (.loop i a b body) σ [] σ
  | loopStep {i a b body σ σ₁ σ₂ tr₁ tr₂} : (σ.v32 i).toNat < (b.eval σ).toNat →
    Exec env .run body σ tr₁ σ₁ →
    Exec env .iter (.loop i a b body) (σ₁.set .w32 i (σ₁.v32 i + 1)) tr₂ σ₂ →
    Exec env .iter (.loop i a b body) σ (tr₁ ++ tr₂) σ₂

/-- The statement runs to completion without a fault. -/
abbrev Runs (env : BufEnv) (s : Stmt) (σ : State) (tr : Trace) (σ' : State) : Prop :=
  Exec env .run s σ tr σ'

/-- The source thread is deterministic. -/
theorem Exec.deterministic {env : BufEnv} {ph s σ tr₁ σ₁ tr₂ σ₂}
    (h₁ : Exec env ph s σ tr₁ σ₁) (h₂ : Exec env ph s σ tr₂ σ₂) : tr₁ = tr₂ ∧ σ₁ = σ₂ := by
  induction h₁ generalizing tr₂ σ₂ with
  | skip => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq a b =>
      obtain ⟨rfl, rfl⟩ := ih₁ a
      obtain ⟨rfl, rfl⟩ := ih₂ b
      exact ⟨rfl, rfl⟩
  | decl => cases h₂; exact ⟨rfl, rfl⟩
  | assign => cases h₂; exact ⟨rfl, rfl⟩
  | bin => cases h₂; exact ⟨rfl, rfl⟩
  | shift => cases h₂; exact ⟨rfl, rfl⟩
  | widen => cases h₂; exact ⟨rfl, rfl⟩
  | narrow => cases h₂; exact ⟨rfl, rfl⟩
  | load => cases h₂; exact ⟨rfl, rfl⟩
  | store => cases h₂; exact ⟨rfl, rfl⟩
  | ifTrue hc _ ih =>
    cases h₂ with
    | ifTrue _ a => exact ih a
    | ifFalse hc' => rw [hc] at hc'; cases hc'
  | ifFalse hc =>
    cases h₂ with
    | ifTrue hc' _ => rw [hc] at hc'; cases hc'
    | ifFalse => exact ⟨rfl, rfl⟩
  | elseTrue hc _ ih =>
    cases h₂ with
    | elseTrue _ a => exact ih a
    | elseFalse hc' _ => rw [hc] at hc'; cases hc'
  | elseFalse hc _ ih =>
    cases h₂ with
    | elseTrue hc' _ => rw [hc] at hc'; cases hc'
    | elseFalse _ a => exact ih a
  | loopInit _ ih => cases h₂ with | loopInit a => exact ih a
  | loopDone hc =>
    cases h₂ with
    | loopDone => exact ⟨rfl, rfl⟩
    | loopStep hc' _ _ => exact absurd hc' hc
  | loopStep hc _ _ ih₁ ih₂ =>
    cases h₂ with
    | loopDone hc' => exact absurd hc hc'
    | loopStep _ a b =>
      obtain ⟨rfl, rfl⟩ := ih₁ a
      obtain ⟨rfl, rfl⟩ := ih₂ b
      exact ⟨rfl, rfl⟩

end Kern
