import Proofs.Kern.Kernels.MontMulMem
import Proofs.Kern.Ast.MontMul

/-! The body of `MontMul` against the arithmetic model, for one thread.

`body_triple` at the end of this file: the syntax tree the compiler
compiles (`Ast.MontMul.body`), run by one thread from the memory of a
launch, stays in bounds and inside the contract's footprint, and leaves in
its scratch words and its destination slot exactly what
`Arith.Mont.montMulCore` computes from the limbs of its two source slots
and of the modulus. Only layout facts are assumed (`Job.Ok`); the
arithmetic contract (`m·mp ≡ -1`, `A·B < m·R`) is not needed here.

The proof follows the loops of the kernel. Memory is described by
`Job.Mem S D μ`: `μ` is the initial memory except that the scratch words
are the limb vector `S` and the destination slot is `D`. A store to a
scratch word or a destination limb is `Arith.Mont.upd` on `S` or `D`
(`Mem.storeS`, `Mem.storeD`); a load of a source limb, a modulus limb or a
scratch word reads the model's vector (`Mem.readA`, …), which for the
sources uses that the destination slot is neither source slot. The two
source slots may be the same slot. Each loop invariant says that `S`, `D`
and the carry variable are the model's loop state after `k` iterations
(`macStep`, `redStep`, `outerStep`, `subStep`); each straight-line block
is executed symbolically (`kstep`). Line numbers refer to
`src/math/big/_gen/kernels/montmul.go`. -/
namespace Kern.MontMul
open Arith.Mont (Limbs upd macStep macPhase redStep redPhase outerStep subStep finish montMulCore)
open Kern.Mont Ast.MontMul

/-- What one working thread of a launch sees: the buffers, the memory at
    the start of the launch, its `tx`, and the parameters `mp` and `n`. -/
structure Job where
  env : BufEnv
  mem : Memory
  cx : U32
  cmp : U32
  cn : U32

namespace Job
variable (J : Job)

/-- Limbs per slot. -/
def N : Nat := J.cn.toNat

/-- The slot numbers `a[tx]`, `b[tx]`, `d[tx]`. -/
def ka : U32 := J.mem (J.env.addr «a» J.cx)
def kb : U32 := J.mem (J.env.addr «b» J.cx)
def kd : U32 := J.mem (J.env.addr «d» J.cx)

/-- The offsets the kernel computes: of the three slots in `p` and of the
    thread's scratch in `s`. -/
def oa : U32 := J.ka * J.cn
def ob : U32 := J.kb * J.cn
def od : U32 := J.kd * J.cn
def os : U32 := J.cx * (J.cn + 1)

/-- The operands, the modulus, and the initial scratch and destination. -/
def A : Limbs := limbs J.env J.mem «p» J.oa
def B : Limbs := limbs J.env J.mem «p» J.ob
def M : Limbs := limbs J.env J.mem «m» 0
def S0 : Limbs := limbs J.env J.mem «s» J.os
def D0 : Limbs := limbs J.env J.mem «p» J.od

/-- The thread's inputs: `a[tx]`, `b[tx]`, `d[tx]`, slots `a[tx]` and
    `b[tx]` of `p`, and the `n` limbs of `m`. -/
def In (x : Addr) : Prop :=
  x = J.env.addr «a» J.cx ∨ x = J.env.addr «b» J.cx ∨ x = J.env.addr «d» J.cx ∨
  InSpan J.env «p» J.oa J.N x ∨ InSpan J.env «p» J.ob J.N x ∨ InSpan J.env «m» 0 J.N x

/-- Cells the thread loads: its inputs and its `n+1` scratch words. -/
def Rd (x : Addr) : Prop := J.In x ∨ InSpan J.env «s» J.os (J.N + 1) x

/-- Cells the thread stores: slot `d[tx]` of `p` and its scratch words. -/
def Wr (x : Addr) : Prop :=
  InSpan J.env «p» J.od J.N x ∨ InSpan J.env «s» J.os (J.N + 1) x

/-- The contract of a working thread. -/
structure Ok : Prop where
  valid : J.env.Valid 6
  /-- `tx` indexes `a`, `b`, `d` -/
  idxA : J.cx.toNat < J.env.len «a»
  idxB : J.cx.toNat < J.env.len «b»
  idxD : J.cx.toNat < J.env.len «d»
  /-- `m` has `n` limbs -/
  lenM : J.N ≤ J.env.len «m»
  /-- the three slots lie in `p`, whose indices fit in a u32 -/
  slotA : (J.ka.toNat + 1) * J.N ≤ J.env.len «p»
  slotB : (J.kb.toNat + 1) * J.N ≤ J.env.len «p»
  slotD : (J.kd.toNat + 1) * J.N ≤ J.env.len «p»
  lenP : J.env.len «p» ≤ 2^32
  /-- the scratch region lies in `s`, and its end `te` does not wrap -/
  scratch : (J.cx.toNat + 1) * (J.N + 1) ≤ J.env.len «s»
  te32 : (J.cx.toNat + 1) * (J.N + 1) < 2^32
  /-- the destination slot is neither operand slot -/
  neA : J.kd ≠ J.ka
  neB : J.kd ≠ J.kb
  /-- `p`, `s` and `m` do not overlap -/
  apartPS : Apart J.env «p» «s»
  apartPM : Apart J.env «p» «m»
  apartSM : Apart J.env «s» «m»

variable {J}

/-- `n + 1` is a u32. -/
theorem Ok.n32 (ok : J.Ok) : J.N + 1 < 2^32 := by
  have h := ok.te32
  rw [Nat.succ_mul] at h
  omega

/-- The offset `k * n` of slot `k` does not wrap, and the slot is a span. -/
private theorem slot_span {env : BufEnv} {k n : U32}
    (hlen : (k.toNat + 1) * n.toNat ≤ env.len «p») (h32 : env.len «p» ≤ 2^32) :
    (k * n).toNat = k.toNat * n.toNat ∧ Span env «p» (k * n) n.toNat := by
  rw [Nat.succ_mul] at hlen
  have e : (k * n).toNat = k.toNat * n.toNat := by
    rw [BitVec.toNat_mul]
    rcases Nat.eq_zero_or_pos n.toNat with h | h
    · rw [h]; rfl
    · exact Nat.mod_eq_of_lt (by omega)
  exact ⟨e, by rw [e]; exact hlen, by rw [e]; omega⟩

theorem Ok.oa_toNat (ok : J.Ok) : J.oa.toNat = J.ka.toNat * J.N := (slot_span ok.slotA ok.lenP).1
theorem Ok.ob_toNat (ok : J.Ok) : J.ob.toNat = J.kb.toNat * J.N := (slot_span ok.slotB ok.lenP).1
theorem Ok.od_toNat (ok : J.Ok) : J.od.toNat = J.kd.toNat * J.N := (slot_span ok.slotD ok.lenP).1
theorem Ok.spanA (ok : J.Ok) : Span J.env «p» J.oa J.N := (slot_span ok.slotA ok.lenP).2
theorem Ok.spanB (ok : J.Ok) : Span J.env «p» J.ob J.N := (slot_span ok.slotB ok.lenP).2
theorem Ok.spanD (ok : J.Ok) : Span J.env «p» J.od J.N := (slot_span ok.slotD ok.lenP).2

/-- The scratch offset `tx * (n + 1)` does not wrap. -/
theorem Ok.os_toNat (ok : J.Ok) : J.os.toNat = J.cx.toNat * (J.N + 1) := by
  have h := ok.te32
  have hn := ok.n32
  rw [Nat.succ_mul] at h
  have e : (J.cn + 1).toNat = J.N + 1 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hn
  show (J.cx * (J.cn + 1)).toNat = _
  rw [BitVec.toNat_mul, e]; exact Nat.mod_eq_of_lt (by omega)

theorem Ok.spanS (ok : J.Ok) : Span J.env «s» J.os (J.N + 1) := by
  have h := ok.te32
  have hs := ok.scratch
  rw [Nat.succ_mul] at h hs
  exact ⟨by rw [ok.os_toNat]; exact hs, by rw [ok.os_toNat]; omega⟩

theorem Ok.spanM (ok : J.Ok) : Span J.env «m» 0 J.N :=
  ⟨by have := ok.lenM; simpa using this, by have := ok.n32; simp; omega⟩

/-! ### Memory during the multiply -/

/-- The memory of a working thread: unchanged outside its write footprint,
    with scratch words `S` and destination slot `D`. -/
structure Mem (J : Job) (S D : Limbs) (μ : Memory) : Prop where
  frame : ∀ x, ¬ J.Wr x → μ x = J.mem x
  scratch : ∀ j, j ≤ J.N → μ (J.env.addr «s» (J.os + BitVec.ofNat 32 j)) = S j
  dest : ∀ j, j < J.N → μ (J.env.addr «p» (J.od + BitVec.ofNat 32 j)) = D j

namespace Mem
variable {S D : Limbs} {μ : Memory}

/-- The initial memory. -/
theorem init : J.Mem J.S0 J.D0 J.mem := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A limb of slot `a[tx]` still has its initial value: it is neither a
    destination limb (`d[tx] ≠ a[tx]`) nor a scratch word. -/
theorem readA (ok : J.Ok) (h : J.Mem S D μ) {j : Nat} (hj : j < J.N) :
    μ (J.env.addr «p» (J.oa + BitVec.ofNat 32 j)) = J.A j := by
  refine h.frame _ ?_
  rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
  · refine ok.spanA.ne ok.valid (by decide) ok.spanD hj hk ?_ e
    rw [ok.oa_toNat, ok.od_toNat]
    exact slot_ne (fun e => ok.neA (BitVec.eq_of_toNat_eq e.symm)) hj hk
  · exact ok.spanA.apart ok.apartPS hj (ok.spanS.inb hk) e

theorem readB (ok : J.Ok) (h : J.Mem S D μ) {j : Nat} (hj : j < J.N) :
    μ (J.env.addr «p» (J.ob + BitVec.ofNat 32 j)) = J.B j := by
  refine h.frame _ ?_
  rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
  · refine ok.spanB.ne ok.valid (by decide) ok.spanD hj hk ?_ e
    rw [ok.ob_toNat, ok.od_toNat]
    exact slot_ne (fun e => ok.neB (BitVec.eq_of_toNat_eq e.symm)) hj hk
  · exact ok.spanB.apart ok.apartPS hj (ok.spanS.inb hk) e

theorem readM (ok : J.Ok) (h : J.Mem S D μ) {j : Nat} (hj : j < J.N) :
    μ (J.env.addr «m» (BitVec.ofNat 32 j)) = J.M j := by
  have e : J.M j = J.mem (J.env.addr «m» (BitVec.ofNat 32 j)) := by
    show J.mem (J.env.addr «m» (0 + BitVec.ofNat 32 j)) = _
    rw [show (0 : U32) + BitVec.ofNat 32 j = BitVec.ofNat 32 j from BitVec.zero_add _]
  have hb : (BitVec.ofNat 32 j).toNat < J.env.len «m» := by
    have := ok.spanM.inb hj
    rwa [show (0 : U32) + BitVec.ofNat 32 j = BitVec.ofNat 32 j from BitVec.zero_add _] at this
  rw [e]
  refine h.frame _ ?_
  rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
  · exact ok.spanD.apart ok.apartPM hk hb e.symm
  · exact ok.spanS.apart ok.apartSM hk hb e.symm

/-- A store to scratch word `j`. -/
theorem storeS (ok : J.Ok) (h : J.Mem S D μ) {j : Nat} (hj : j ≤ J.N) (v : U32) :
    J.Mem (upd S j v) D (update μ (J.env.addr «s» (J.os + BitVec.ofNat 32 j)) v) := by
  refine ⟨fun x hx => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [update_other _ _ _ _ (fun e => hx (.inr ⟨j, by omega, e⟩))]; exact h.frame x hx
  · by_cases e : k = j
    · subst e; rw [update_same, Arith.Mont.upd_same]
    · rw [update_other _ _ _ _ (fun e' => e (ok.spanS.inj ok.valid (by decide) (by omega)
        (by omega) e')), Arith.Mont.upd_other _ _ _ _ e]
      exact h.scratch k hk
  · rw [update_other _ _ _ _ (ok.spanD.apart ok.apartPS hk (ok.spanS.inb (by omega)))]
    exact h.dest k hk

/-- A store to destination limb `j`. -/
theorem storeD (ok : J.Ok) (h : J.Mem S D μ) {j : Nat} (hj : j < J.N) (v : U32) :
    J.Mem S (upd D j v) (update μ (J.env.addr «p» (J.od + BitVec.ofNat 32 j)) v) := by
  refine ⟨fun x hx => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [update_other _ _ _ _ (fun e => hx (.inl ⟨j, hj, e⟩))]; exact h.frame x hx
  · rw [update_other _ _ _ _ (fun e =>
      ok.spanD.apart ok.apartPS hj (ok.spanS.inb (by omega : k < J.N + 1)) e.symm)]
    exact h.scratch k hk
  · by_cases e : k = j
    · subst e; rw [update_same, Arith.Mont.upd_same]
    · rw [update_other _ _ _ _ (fun e' => e (ok.spanD.inj ok.valid (by decide) hk hj e')),
        Arith.Mont.upd_other _ _ _ _ e]
      exact h.dest k hk

theorem read0 (h : J.Mem S D μ) : μ (J.env.addr «s» J.os) = S 0 := by
  have := h.scratch 0 (Nat.zero_le _)
  rwa [add_ofNat_zero] at this

theorem readM0 (ok : J.Ok) (h : J.Mem S D μ) (hN : 0 < J.N) : μ (J.env.addr «m» 0) = J.M 0 :=
  h.readM ok hN

end Mem

/-! ### Footprint membership -/

theorem rdA {j : Nat} (hj : j < J.N) : J.Rd (J.env.addr «p» (J.oa + BitVec.ofNat 32 j)) :=
  .inl (.inr (.inr (.inr (.inl ⟨j, hj, rfl⟩))))
theorem rdB {j : Nat} (hj : j < J.N) : J.Rd (J.env.addr «p» (J.ob + BitVec.ofNat 32 j)) :=
  .inl (.inr (.inr (.inr (.inr (.inl ⟨j, hj, rfl⟩)))))
theorem rdM {j : Nat} (hj : j < J.N) : J.Rd (J.env.addr «m» (BitVec.ofNat 32 j)) :=
  .inl (.inr (.inr (.inr (.inr (.inr ⟨j, hj, congrArg _ (BitVec.zero_add _).symm⟩)))))
theorem rdS {j : Nat} (hj : j ≤ J.N) : J.Rd (J.env.addr «s» (J.os + BitVec.ofNat 32 j)) :=
  .inr ⟨j, by omega, rfl⟩
theorem wrS {j : Nat} (hj : j ≤ J.N) : J.Wr (J.env.addr «s» (J.os + BitVec.ofNat 32 j)) :=
  .inr ⟨j, by omega, rfl⟩
theorem wrD {j : Nat} (hj : j < J.N) : J.Wr (J.env.addr «p» (J.od + BitVec.ofNat 32 j)) :=
  .inl ⟨j, hj, rfl⟩

theorem Ok.inbS (ok : J.Ok) {j : Nat} (hj : j ≤ J.N) :
    (J.os + BitVec.ofNat 32 j).toNat < J.env.len «s» := ok.spanS.inb (by omega)

theorem Ok.inbM (ok : J.Ok) {j : Nat} (hj : j < J.N) :
    (BitVec.ofNat 32 j).toNat < J.env.len «m» := by
  have := ok.spanM.inb hj
  rwa [show (0 : U32) + BitVec.ofNat 32 j = BitVec.ofNat 32 j from BitVec.zero_add _] at this

theorem rdS0 : J.Rd (J.env.addr «s» J.os) := by
  have := rdS (J := J) (Nat.zero_le J.N)
  rwa [add_ofNat_zero] at this

theorem Ok.inbS0 (ok : J.Ok) : J.os.toNat < J.env.len «s» := by
  have := ok.inbS (Nat.zero_le J.N)
  rwa [add_ofNat_zero] at this

theorem rdM0 (hN : 0 < J.N) : J.Rd (J.env.addr «m» 0) := rdM hN

theorem Ok.inbM0 (ok : J.Ok) (hN : 0 < J.N) : (0 : U32).toNat < J.env.len «m» := ok.inbM hN

/-- The scratch indices up to and including the end `te` do not wrap. -/
theorem Ok.os_add (ok : J.Ok) {k : Nat} (hk : k ≤ J.N + 1) :
    (J.os + BitVec.ofNat 32 k).toNat = J.os.toNat + k := by
  have h := ok.te32
  rw [Nat.succ_mul, ← ok.os_toNat] at h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^32),
    Nat.mod_eq_of_lt (by omega)]

theorem ofNat_N : BitVec.ofNat 32 J.N = J.cn := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt J.cn.isLt

/-- A loop counter below `n` is its own u32. -/
theorem Ok.toNat_ofNat (ok : J.Ok) {j : Nat} (hj : j ≤ J.N) : (BitVec.ofNat 32 j).toNat = j := by
  have := ok.n32
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-! ### Variables -/

/-- The variables that keep their value from the set-up to the end. -/
structure Fixed (J : Job) (v : Nat → U32) : Prop where
  hmp : v «mp» = J.cmp
  hn : v «n» = J.cn
  hzero : v «zero» = 0
  hone : v «one» = 1
  hao : v «ao» = J.oa
  hbo : v «bo» = J.ob
  hdo : v «do» = J.od
  hto : v «to» = J.os
  htn : v «tn» = J.os + BitVec.ofNat 32 J.N

/-- Assigning a variable after `tn` keeps the fixed ones. -/
theorem fixed_update {v : Nat → U32} {k : Nat} (hk : 13 ≤ k) (x : U32) :
    J.Fixed (update v k x) ↔ J.Fixed v := by
  have e : ∀ j, j < 13 → update v k x j = v j := fun j hj => update_other _ _ _ _ (by omega)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [← e _ (by decide)]; assumption)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [e _ (by decide)]; assumption)

/-! ### Symbolic execution -/

theorem loop_zero {σ : Type} (f : Nat → σ → σ) (lo : Nat) (st : σ) :
    Arith.Mont.loop f lo 0 st = st := rfl
theorem loop_succ {σ : Type} (f : Nat → σ → σ) (lo k : Nat) (st : σ) :
    Arith.Mont.loop f lo (k + 1) st = f (lo + k) (Arith.Mont.loop f lo k st) := rfl

/-- Looking up a variable after an assignment. Stated for variable maps
    only, so that it does not unfold stores to memory. -/
theorem var_update {β : Type} (f : Nat → β) (k j : Nat) (v : β) :
    update f k v j = if j = k then v else f j := rfl

theorem toNat_32 : (32 : U32).toNat = 32 := rfl
theorem toNat_63 : (63 : U32).toNat = 63 := rfl

/-- Symbolic execution of straight-line code: unfold `wp`, evaluate
    operands, and resolve every variable lookup. -/
macro "kstep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [wp, wpPre, Opd.eval_var32, Opd.eval_var64, Opd.eval_lit, State.set32_v32,
    State.set32_v64, State.set64_v32, State.set64_v64, State.set_mem, BinOp.eval, ShiftOp.eval,
    toNat_32, toNat_63, var_update, «p», «a», «b», «d», «m», «s», «tx», «ty», «mp», «n»,
    «jobs», «zero», «one», «ao», «bo», «do», «n1», «to», «tn», «te», «ix», «w», «u», «j0», «i»,
    «j1», «j2», «j3», «j4», «bw», «uw», «pr», «t», «c», «th», «br», Nat.reduceEqDiff,
    Nat.reduceLeDiff, ↓reduceIte, fixed_update, ofNat_succ, loop_zero, loop_succ, Nat.zero_add,
    true_and, and_true, $ts,*])

/-! ### The loops -/

/-- Lines 44-55, the body of the multiply-accumulate loop. -/
def macBody : Stmt :=
  .bin .w32 «ix» .add (.var «ao») (.var «j1») ;;
  .load «w» «p» (.var «ix») ;;
  .widen «pr» (.var «w») ;;
  .bin .w64 «pr» .mul (.var «pr») (.var «bw») ;;
  .bin .w32 «ix» .add (.var «to») (.var «j1») ;;
  .load «w» «s» (.var «ix») ;;
  .widen «t» (.var «w») ;;
  .bin .w64 «pr» .add (.var «pr») (.var «t») ;;
  .bin .w64 «pr» .add (.var «pr») (.var «c») ;;
  .narrow «w» (.var «pr») ;;
  .store «s» (.var «ix») (.var «w») ;;
  .shift .w64 «c» .shr (.var «pr») 32

/-- The multiply-accumulate loop iterates `macStep` on (scratch, `c`). -/
theorem mac_loop (ok : J.Ok) (S D : Limbs) (vbw : U64) (vi : U32) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «bw» = vbw ∧ σ.v64 «c» = 0 ∧
        J.Mem S D σ.mem)
      (.loop «j1» (.var «zero») (.var «n») macBody)
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «bw» = vbw ∧
        σ.v64 «c» = (Arith.Mont.loop (macStep J.A vbw) 0 J.N (S, 0)).2 ∧
        J.Mem (Arith.Mont.loop (macStep J.A vbw) 0 J.N (S, 0)).1 D σ.mem) := by
  refine Triple.countFrom (fun k σ => J.Fixed σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «bw» = vbw ∧
      σ.v32 «j1» = BitVec.ofNat 32 k ∧
      σ.v64 «c» = (Arith.Mont.loop (macStep J.A vbw) 0 k (S, 0)).2 ∧
      J.Mem (Arith.Mont.loop (macStep J.A vbw) 0 k (S, 0)).1 D σ.mem) 0 J.N ?_ ?_ ?_ ?_
  · intro σ ⟨hF, hi, hbw, hc, hm⟩
    kstep [hF, hF.hzero, hi, hbw, hc, hm]
    rfl
  · intro k σ hk ⟨hF, hi, hbw, hj, hc, hm⟩
    kstep [hF.hn, hj, ok.toNat_ofNat hk]
    rfl
  · intro k hk
    refine Triple.block ?_
    intro σ ⟨hF, hi, hbw, hj, hc, hm⟩
    kstep [macBody, hF, hF.hao, hF.hto, hi, hbw, hj, hc, hm.readA ok hk,
      hm.scratch k (Nat.le_of_lt hk), ok.spanA.inb hk, rdA hk, ok.inbS (Nat.le_of_lt hk),
      rdS (Nat.le_of_lt hk), wrS (Nat.le_of_lt hk), macStep]
    exact hm.storeS ok (Nat.le_of_lt hk) _
  · intro σ ⟨hF, hi, hbw, hj, hc, hm⟩
    exact ⟨hF, hi, hbw, hc, hm⟩

/-- Lines 73-84, the body of the reduction loop. -/
def redBody : Stmt :=
  .load «w» «m» (.var «j2») ;;
  .widen «pr» (.var «w») ;;
  .bin .w64 «pr» .mul (.var «pr») (.var «uw») ;;
  .bin .w32 «ix» .add (.var «to») (.var «j2») ;;
  .load «w» «s» (.var «ix») ;;
  .widen «t» (.var «w») ;;
  .bin .w64 «pr» .add (.var «pr») (.var «t») ;;
  .bin .w64 «pr» .add (.var «pr») (.var «c») ;;
  .bin .w32 «ix» .sub (.var «ix») (.lit 1) ;;
  .narrow «w» (.var «pr») ;;
  .store «s» (.var «ix») (.var «w») ;;
  .shift .w64 «c» .shr (.var «pr») 32

/-- The reduction loop iterates `redStep` on (scratch, `c`), for
    `j2 = 1 .. n-1`. -/
theorem red_loop (ok : J.Ok) (hN : 1 ≤ J.N) (S D : Limbs) (vuw vth c0 : U64) (vi : U32) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «uw» = vuw ∧ σ.v64 «th» = vth ∧
        σ.v64 «c» = c0 ∧ J.Mem S D σ.mem)
      (.loop «j2» (.var «one») (.var «n») redBody)
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «uw» = vuw ∧ σ.v64 «th» = vth ∧
        σ.v64 «c» = (Arith.Mont.loop (redStep J.M vuw) 1 (J.N - 1) (S, c0)).2 ∧
        J.Mem (Arith.Mont.loop (redStep J.M vuw) 1 (J.N - 1) (S, c0)).1 D σ.mem) := by
  refine Triple.countFrom (fun k σ => J.Fixed σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «uw» = vuw ∧
      σ.v64 «th» = vth ∧ σ.v32 «j2» = BitVec.ofNat 32 (k + 1) ∧
      σ.v64 «c» = (Arith.Mont.loop (redStep J.M vuw) 1 k (S, c0)).2 ∧
      J.Mem (Arith.Mont.loop (redStep J.M vuw) 1 k (S, c0)).1 D σ.mem) 1 (J.N - 1) ?_ ?_ ?_ ?_
  · intro σ ⟨hF, hi, huw, hth, hc, hm⟩
    kstep [hF, hF.hone, hi, huw, hth, hc, hm]
    rfl
  · intro k σ hk ⟨hF, hi, huw, hth, hj, hc, hm⟩
    kstep [hF.hn, hj, ok.toNat_ofNat (by omega : k + 1 ≤ J.N)]
    exact ⟨by omega, show J.N = 1 + (J.N - 1) by omega⟩
  · intro k hk
    have hk1 : k + 1 < J.N := by omega
    refine Triple.block ?_
    intro σ ⟨hF, hi, huw, hth, hj, hc, hm⟩
    kstep [redBody, hF, hF.hto, hi, huw, hth, hj, hc, hm.readM ok hk1,
      hm.scratch (k + 1) (Nat.le_of_lt hk1), ok.inbM hk1, rdM hk1, ok.inbS (Nat.le_of_lt hk1),
      rdS (Nat.le_of_lt hk1), add_ofNat_sub_one J.os (Nat.le_add_left 1 k), Nat.add_sub_cancel,
      ok.inbS (by omega : k ≤ J.N), wrS (by omega : k ≤ J.N), Nat.add_comm 1 k, redStep]
    exact hm.storeS ok (by omega) _
  · intro σ ⟨hF, hi, huw, hth, hj, hc, hm⟩
    exact ⟨hF, hi, huw, hth, hc, hm⟩

/-- Lines 39-95, the body of the outer loop. -/
def outerBody : Stmt :=
  .bin .w32 «ix» .add (.var «bo») (.var «i») ;;
  .load «w» «p» (.var «ix») ;;
  .widen «bw» (.var «w») ;;
  .assign .w64 «c» (.lit 0) ;;
  .loop «j1» (.var «zero») (.var «n») macBody ;;
  .load «w» «s» (.var «tn») ;;
  .widen «t» (.var «w») ;;
  .bin .w64 «t» .add (.var «t») (.var «c») ;;
  .narrow «w» (.var «t») ;;
  .store «s» (.var «tn») (.var «w») ;;
  .shift .w64 «th» .shr (.var «t») 32 ;;
  .load «w» «s» (.var «to») ;;
  .bin .w32 «u» .mul (.var «w») (.var «mp») ;;
  .widen «uw» (.var «u») ;;
  .widen «t» (.var «w») ;;
  .load «w» «m» (.lit 0) ;;
  .widen «pr» (.var «w») ;;
  .bin .w64 «pr» .mul (.var «pr») (.var «uw») ;;
  .bin .w64 «pr» .add (.var «pr») (.var «t») ;;
  .shift .w64 «c» .shr (.var «pr») 32 ;;
  .loop «j2» (.var «one») (.var «n») redBody ;;
  .load «w» «s» (.var «tn») ;;
  .widen «t» (.var «w») ;;
  .bin .w64 «t» .add (.var «t») (.var «c») ;;
  .narrow «w» (.var «t») ;;
  .bin .w32 «ix» .sub (.var «tn») (.lit 1) ;;
  .store «s» (.var «ix») (.var «w») ;;
  .shift .w64 «c» .shr (.var «t») 32 ;;
  .bin .w64 «th» .add (.var «th») (.var «c») ;;
  .narrow «w» (.var «th») ;;
  .store «s» (.var «tn») (.var «w»)

/-- One iteration of the outer loop is `outerStep` on the scratch words. -/
theorem outer_step (ok : J.Ok) {k : Nat} (hk : k < J.N) (S D : Limbs) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «i» = BitVec.ofNat 32 k ∧ J.Mem S D σ.mem)
      outerBody
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «i» = BitVec.ofNat 32 k ∧
        J.Mem (outerStep J.A J.B J.M J.cmp J.N k S) D σ.mem) := by
  have hN : 1 ≤ J.N := by omega
  refine Triple.peel 4 ?_ (Triple.seq
    (mac_loop ok S D ((J.B k).setWidth 64) (BitVec.ofNat 32 k)) ?_)
  · intro σ ⟨hF, hi, hm⟩
    kstep [outerBody, hF, hF.hbo, hi, hm, hm.readB ok hk, ok.spanB.inb hk, rdB hk]
  refine Triple.peel 15 ?_ (Triple.seq
    (red_loop ok hN (macPhase J.A ((J.B k).setWidth 64) J.N S).1 D
      (((macPhase J.A ((J.B k).setWidth 64) J.N S).1 0 * J.cmp).setWidth 64)
      (macPhase J.A ((J.B k).setWidth 64) J.N S).2
      (((J.M 0).setWidth 64 * ((macPhase J.A ((J.B k).setWidth 64) J.N S).1 0 * J.cmp).setWidth 64 +
        ((macPhase J.A ((J.B k).setWidth 64) J.N S).1 0).setWidth 64) >>> (32 : Nat))
      (BitVec.ofNat 32 k)) ?_)
  · intro σ ⟨hF, hi, hbw, hc, hm⟩
    have hm1 := fun v => hm.storeS ok (Nat.le_refl J.N) v
    kstep [hF, hF.htn, hF.hto, hF.hmp, hi, hc, hm.scratch J.N (Nat.le_refl _),
      ok.inbS (Nat.le_refl J.N), rdS (Nat.le_refl J.N), wrS (Nat.le_refl J.N),
      fun v => (hm1 v).read0, fun v => (hm1 v).readM0 ok hN, ok.inbS0, rdS0, ok.inbM0 hN,
      rdM0 hN, macPhase]
    exact hm1 _
  · refine Triple.block ?_
    intro σ ⟨hF, hi, huw, hth, hc, hm⟩
    have hm1 := fun v => hm.storeS ok (Nat.sub_le J.N 1) v
    have hm2 := fun v v' => (hm1 v).storeS ok (Nat.le_refl J.N) v'
    kstep [hF, hF.htn, hi, hth, hc, hm.scratch J.N (Nat.le_refl _),
      ok.inbS (Nat.le_refl J.N), rdS (Nat.le_refl J.N), wrS (Nat.le_refl J.N),
      add_ofNat_sub_one J.os hN, ok.inbS (Nat.sub_le J.N 1), wrS (Nat.sub_le J.N 1),
      outerStep, redPhase]
    exact hm2 _ _

/-- The outer loop iterates `outerStep` over the limbs of the second operand. -/
theorem outer_loop (ok : J.Ok) (S D : Limbs) :
    Triple J.env J.Rd J.Wr (fun σ => J.Fixed σ.v32 ∧ J.Mem S D σ.mem)
      (.loop «i» (.var «zero») (.var «n») outerBody)
      (fun σ => J.Fixed σ.v32 ∧
        J.Mem (Arith.Mont.loop (outerStep J.A J.B J.M J.cmp J.N) 0 J.N S) D σ.mem) := by
  refine Triple.countFrom (fun k σ => J.Fixed σ.v32 ∧ σ.v32 «i» = BitVec.ofNat 32 k ∧
      J.Mem (Arith.Mont.loop (outerStep J.A J.B J.M J.cmp J.N) 0 k S) D σ.mem) 0 J.N ?_ ?_ ?_ ?_
  · intro σ ⟨hF, hm⟩
    kstep [hF, hF.hzero, hm]
    rfl
  · intro k σ hk ⟨hF, hi, hm⟩
    kstep [hF.hn, hi, ok.toNat_ofNat hk]
    rfl
  · intro k hk
    refine (outer_step ok hk _ D).post ?_
    intro σ ⟨hF, hi, hm⟩
    kstep [hF, hi, hm]
  · intro σ ⟨hF, hi, hm⟩
    exact ⟨hF, hm⟩

/-- `for j0 := to; j0 < te; j0++ { s[j0] = 0 }` clears the scratch words. -/
theorem zero_loop (ok : J.Ok) (S D : Limbs) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «te» = J.os + BitVec.ofNat 32 (J.N + 1) ∧ J.Mem S D σ.mem)
      (.loop «j0» (.var «to») (.var «te») (.store «s» (.var «j0») (.lit 0)))
      (fun σ => J.Fixed σ.v32 ∧
        J.Mem (Arith.Mont.loop (fun j s => upd s j 0) 0 (J.N + 1) S) D σ.mem) := by
  refine Triple.countFrom (fun k σ => J.Fixed σ.v32 ∧
      σ.v32 «te» = J.os + BitVec.ofNat 32 (J.N + 1) ∧ σ.v32 «j0» = J.os + BitVec.ofNat 32 k ∧
      J.Mem (Arith.Mont.loop (fun j s => upd s j 0) 0 k S) D σ.mem) J.os.toNat (J.N + 1)
      ?_ ?_ ?_ ?_
  · intro σ ⟨hF, hte, hm⟩
    kstep [hF, hF.hto, hte, hm, add_ofNat_zero]
  · intro k σ hk ⟨hF, hte, hj, hm⟩
    kstep [hte, hj, ok.os_add hk, ok.os_add (Nat.le_refl _)]
  · intro k hk
    refine Triple.block ?_
    intro σ ⟨hF, hte, hj, hm⟩
    kstep [hF, hte, hj, ok.inbS (Nat.le_of_lt_succ hk), wrS (Nat.le_of_lt_succ hk),
      add_ofNat_succ]
    exact hm.storeS ok (Nat.le_of_lt_succ hk) _
  · intro σ ⟨hF, hte, hj, hm⟩
    exact ⟨hF, hm⟩

/-- Lines 99-109, the body of the trial subtraction. -/
def subBody : Stmt :=
  .bin .w32 «ix» .add (.var «to») (.var «j3») ;;
  .load «w» «s» (.var «ix») ;;
  .widen «t» (.var «w») ;;
  .load «w» «m» (.var «j3») ;;
  .widen «pr» (.var «w») ;;
  .bin .w64 «t» .sub (.var «t») (.var «pr») ;;
  .bin .w64 «t» .sub (.var «t») (.var «br») ;;
  .shift .w64 «br» .shr (.var «t») 63 ;;
  .narrow «w» (.var «t») ;;
  .bin .w32 «ix» .add (.var «do») (.var «j3») ;;
  .store «p» (.var «ix») (.var «w»)

/-- The trial subtraction writes `S - M` to the destination slot. -/
theorem sub_loop (ok : J.Ok) (S D : Limbs) :
    Triple J.env J.Rd J.Wr (fun σ => J.Fixed σ.v32 ∧ σ.v64 «br» = 0 ∧ J.Mem S D σ.mem)
      (.loop «j3» (.var «zero») (.var «n») subBody)
      (fun σ => J.Fixed σ.v32 ∧
        σ.v64 «br» = (Arith.Mont.loop (subStep S J.M) 0 J.N (D, 0)).2 ∧
        J.Mem S (Arith.Mont.loop (subStep S J.M) 0 J.N (D, 0)).1 σ.mem) := by
  refine Triple.countFrom (fun k σ => J.Fixed σ.v32 ∧ σ.v32 «j3» = BitVec.ofNat 32 k ∧
      σ.v64 «br» = (Arith.Mont.loop (subStep S J.M) 0 k (D, 0)).2 ∧
      J.Mem S (Arith.Mont.loop (subStep S J.M) 0 k (D, 0)).1 σ.mem) 0 J.N ?_ ?_ ?_ ?_
  · intro σ ⟨hF, hbr, hm⟩
    kstep [hF, hF.hzero, hbr, hm]
    rfl
  · intro k σ hk ⟨hF, hj, hbr, hm⟩
    kstep [hF.hn, hj, ok.toNat_ofNat hk]
    rfl
  · intro k hk
    refine Triple.block ?_
    intro σ ⟨hF, hj, hbr, hm⟩
    kstep [subBody, hF, hF.hto, hF.hdo, hj, hbr, hm.scratch k (Nat.le_of_lt hk),
      hm.readM ok hk, ok.inbS (Nat.le_of_lt hk), rdS (Nat.le_of_lt hk), ok.inbM hk, rdM hk,
      ok.spanD.inb hk, wrD hk, subStep]
    exact hm.storeD ok hk _
  · intro σ ⟨hF, hj, hbr, hm⟩
    exact ⟨hF, hbr, hm⟩

/-- Lines 115-118, the body of the copy-back loop. -/
def copyBody : Stmt :=
  .bin .w32 «ix» .add (.var «to») (.var «j4») ;;
  .load «w» «s» (.var «ix») ;;
  .bin .w32 «ix» .add (.var «do») (.var «j4») ;;
  .store «p» (.var «ix») (.var «w»)

/-- The copy-back loop writes the scratch words to the destination slot. -/
theorem copy_loop (ok : J.Ok) (S D : Limbs) :
    Triple J.env J.Rd J.Wr (fun σ => J.Fixed σ.v32 ∧ J.Mem S D σ.mem)
      (.loop «j4» (.var «zero») (.var «n») copyBody)
      (fun σ => J.Mem S (Arith.Mont.loop (fun j d => upd d j (S j)) 0 J.N D) σ.mem) := by
  refine Triple.countFrom (fun k σ => J.Fixed σ.v32 ∧ σ.v32 «j4» = BitVec.ofNat 32 k ∧
      J.Mem S (Arith.Mont.loop (fun j d => upd d j (S j)) 0 k D) σ.mem) 0 J.N ?_ ?_ ?_ ?_
  · intro σ ⟨hF, hm⟩
    kstep [hF, hF.hzero, hm]
    rfl
  · intro k σ hk ⟨hF, hj, hm⟩
    kstep [hF.hn, hj, ok.toNat_ofNat hk]
    rfl
  · intro k hk
    refine Triple.block ?_
    intro σ ⟨hF, hj, hm⟩
    kstep [copyBody, hF, hF.hto, hF.hdo, hj, hm.scratch k (Nat.le_of_lt hk),
      ok.inbS (Nat.le_of_lt hk), rdS (Nat.le_of_lt hk), ok.spanD.inb hk, wrD hk]
    exact hm.storeD ok hk _
  · intro σ ⟨hF, hj, hm⟩
    exact hm

/-- Lines 97-120: trial subtraction and conditional copy-back. -/
def finishCode : Stmt :=
  .assign .w64 «br» (.lit 0) ;;
  .loop «j3» (.var «zero») (.var «n») subBody ;;
  .load «w» «s» (.var «tn») ;;
  .narrow «u» (.var «br») ;;
  .ifThen .w32 .lt (.var «w») (.var «u») (.loop «j4» (.var «zero») (.var «n») copyBody)

/-- The conditional subtraction is `finish` on the destination slot. -/
theorem finish_triple (ok : J.Ok) (S D : Limbs) :
    Triple J.env J.Rd J.Wr (fun σ => J.Fixed σ.v32 ∧ J.Mem S D σ.mem) finishCode
      (fun σ => J.Mem S (finish S J.M J.N D) σ.mem) := by
  refine Triple.peel 1 ?_ (Triple.seq (sub_loop ok S D) ?_)
  · intro σ ⟨hF, hm⟩
    kstep [finishCode, hF, hm]
  refine Triple.peel 2 (M := fun σ => J.Fixed σ.v32 ∧ σ.v32 «w» = S J.N ∧
    σ.v32 «u» = (Arith.Mont.loop (subStep S J.M) 0 J.N (D, 0)).2.setWidth 32 ∧
    J.Mem S (Arith.Mont.loop (subStep S J.M) 0 J.N (D, 0)).1 σ.mem) ?_ ?_
  · intro σ ⟨hF, hbr, hm⟩
    kstep [hF, hF.htn, hbr, hm, hm.scratch J.N (Nat.le_refl _), ok.inbS (Nat.le_refl J.N),
      rdS (Nat.le_refl J.N)]
  by_cases hlt : S J.N < (Arith.Mont.loop (subStep S J.M) 0 J.N (D, 0)).2.setWidth 32
  · have e : finish S J.M J.N D = Arith.Mont.loop (fun j d => upd d j (S j)) 0 J.N
        (Arith.Mont.loop (subStep S J.M) 0 J.N (D, 0)).1 := ite_eq_left hlt
    rw [e]
    refine Triple.ifThen (.pre (fun σ h => ⟨h.1.1, h.1.2.2.2⟩) (copy_loop ok S _)) ?_
    intro σ ⟨hF, hw, hu, hm⟩ hc
    rw [BitVec.lt_def] at hlt
    simp only [Cmp.eval, Opd.eval_var32, hw, hu, decide_eq_false_iff_not] at hc
    exact absurd hlt hc
  · have e : finish S J.M J.N D = (Arith.Mont.loop (subStep S J.M) 0 J.N (D, 0)).1 :=
      ite_eq_right hlt
    rw [e]
    refine Triple.ifThen ?_ (fun σ h _ => h.2.2.2)
    intro σ ⟨⟨hF, hw, hu, hm⟩, hc⟩
    rw [BitVec.lt_def] at hlt
    simp only [Cmp.eval, Opd.eval_var32, hw, hu, decide_eq_true_eq] at hc
    exact absurd hc hlt

/-- Lines 25-120: what a thread with a job executes. -/
def active : Stmt :=
  .load «w» «a» (.var «tx») ;;
  .bin .w32 «ao» .mul (.var «w») (.var «n») ;;
  .load «w» «b» (.var «tx») ;;
  .bin .w32 «bo» .mul (.var «w») (.var «n») ;;
  .load «w» «d» (.var «tx») ;;
  .bin .w32 «do» .mul (.var «w») (.var «n») ;;
  .bin .w32 «n1» .add (.var «n») (.lit 1) ;;
  .bin .w32 «to» .mul (.var «tx») (.var «n1») ;;
  .bin .w32 «tn» .add (.var «to») (.var «n») ;;
  .bin .w32 «te» .add (.var «tn») (.lit 1) ;;
  .loop «j0» (.var «to») (.var «te») (.store «s» (.var «j0») (.lit 0)) ;;
  .loop «i» (.var «zero») (.var «n») outerBody ;;
  finishCode

/-- The guarded part of the body is `montMulCore` on the thread's slots. -/
theorem active_triple (ok : J.Ok) :
    Triple J.env J.Rd J.Wr
      (fun σ => σ.v32 «tx» = J.cx ∧ σ.v32 «mp» = J.cmp ∧ σ.v32 «n» = J.cn ∧
        σ.v32 «zero» = 0 ∧ σ.v32 «one» = 1 ∧ σ.mem = J.mem)
      active
      (fun σ => J.Mem (montMulCore J.A J.B J.M J.cmp J.N J.S0 J.D0).1
        (montMulCore J.A J.B J.M J.cmp J.N J.S0 J.D0).2 σ.mem) := by
  refine Triple.peel 10 ?_ (Triple.seq (zero_loop ok J.S0 J.D0)
    (Triple.seq (outer_loop ok _ J.D0) (finish_triple ok _ J.D0)))
  intro σ ⟨htx, hmp, hn, hzero, hone, hmem⟩
  kstep [active, htx, hmp, hn, hzero, hone, hmem, ok.idxA, ok.idxB, ok.idxD]
  refine ⟨.inl (.inl rfl), .inl (.inr (.inl rfl)), .inl (.inr (.inr (.inl rfl))), ?_, ?_, Mem.init⟩
  · constructor <;>
      kstep [hmp, hn, hzero, hone, Job.oa, Job.ob, Job.od, Job.os, Job.ka, Job.kb, Job.kd, ofNat_N]
  · rw [← ofNat_succ, ofNat_N, ← BitVec.add_assoc]; rfl

end Job

/-- **Source level.** Run the body of `MontMul` with coordinates `tx`,
    `ty` and parameters `mp`, `n`, `jobs` from memory `J.mem`. If the
    thread has a job (`ty = 0` and `tx < jobs`) and the contract `J.Ok`
    holds, the body terminates without a bounds fault, loads only `J.Rd`,
    stores only `J.Wr`, and leaves a memory that differs from `J.mem` only
    in the thread's scratch words and destination slot, which hold the two
    results of `montMulCore` on the limbs of slots `a[tx]`, `b[tx]` and of
    `m`. A thread without a job terminates without touching memory. -/
theorem body_triple (J : Job) (cy cjobs : U32)
    (ok : cy = 0 → J.cx.toNat < cjobs.toNat → J.Ok) :
    Triple J.env (fun x => (cy = 0 ∧ J.cx.toNat < cjobs.toNat) ∧ J.Rd x)
      (fun x => (cy = 0 ∧ J.cx.toNat < cjobs.toNat) ∧ J.Wr x)
      (fun σ => σ.v32 «tx» = J.cx ∧ σ.v32 «ty» = cy ∧ σ.v32 «mp» = J.cmp ∧ σ.v32 «n» = J.cn ∧
        σ.v32 «jobs» = cjobs ∧ σ.mem = J.mem)
      body
      (fun σ =>
        (cy = 0 → J.cx.toNat < cjobs.toNat →
          J.Mem (montMulCore J.A J.B J.M J.cmp J.N J.S0 J.D0).1
            (montMulCore J.A J.B J.M J.cmp J.N J.S0 J.D0).2 σ.mem) ∧
        (¬ (cy = 0 ∧ J.cx.toNat < cjobs.toNat) → σ.mem = J.mem)) := by
  refine Triple.peel 19 (M := fun σ => σ.v32 «tx» = J.cx ∧ σ.v32 «ty» = cy ∧
    σ.v32 «mp» = J.cmp ∧ σ.v32 «n» = J.cn ∧ σ.v32 «jobs» = cjobs ∧ σ.v32 «zero» = 0 ∧
    σ.v32 «one» = 1 ∧ σ.mem = J.mem) ?_ (Triple.ifThen (Triple.ifThen ?_ ?_) ?_)
  · intro σ ⟨htx, hty, hmp, hn, hjobs, hmem⟩
    kstep [body, htx, hty, hmp, hn, hjobs, hmem]
  · -- the thread has a job
    intro σ ⟨⟨⟨htx, hty, hmp, hn, hjobs, hzero, hone, hmem⟩, c1⟩, c2⟩
    have hy : cy = 0 := by simpa [Cmp.eval, hty] using c1
    have hx : J.cx.toNat < cjobs.toNat := by simpa [Cmp.eval, htx, hjobs] using c2
    obtain ⟨tr, σ', hr, hw, hq⟩ :=
      Job.active_triple (ok hy hx) σ ⟨htx, hmp, hn, hzero, hone, hmem⟩
    exact ⟨tr, σ', hr, hw.mono (fun _ h => ⟨⟨hy, hx⟩, h⟩) (fun _ h => ⟨⟨hy, hx⟩, h⟩),
      fun _ _ => hq, fun h => absurd ⟨hy, hx⟩ h⟩
  · -- `tx` is not a job
    intro σ ⟨⟨htx, hty, hmp, hn, hjobs, hzero, hone, hmem⟩, _⟩ c2
    have : ¬ J.cx.toNat < cjobs.toNat := by simpa [Cmp.eval, htx, hjobs] using c2
    exact ⟨fun _ h => absurd h this, fun _ => hmem⟩
  · -- `ty` is not row 0
    intro σ ⟨htx, hty, hmp, hn, hjobs, hzero, hone, hmem⟩ c1
    have : ¬ cy = 0 := by simpa [Cmp.eval, hty] using c1
    exact ⟨fun h _ => absurd h this, fun _ => hmem⟩

end Kern.MontMul
