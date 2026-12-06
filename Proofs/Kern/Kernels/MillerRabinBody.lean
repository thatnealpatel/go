import Proofs.Kern.Kernels.MillerRabinMul

/-! The body of `MillerRabin` against the arithmetic model, for one thread.

`body_triple` at the end of this file: the syntax tree the compiler
compiles (`Ast.MillerRabin.body`), run by one thread from the memory of a
launch, stays in bounds and inside the contract's footprint, changes
nothing but its scratch and `v[tx]`, and leaves in `v[tx]` exactly the word
`Arith.Mont.millerRabin` computes, with the kernel's own multiply step
`montMulCore`, from the limbs of its pair record and of the candidate
record the pair names (`Job.verdict`). Only layout facts are assumed
(`Job.Ok`); in particular nothing is assumed about `k` or `64n + k`.

The proof follows the kernel:

* the set-up loop is `mrInitStep` on the scratch and the borrow `br`;
* the selection of operands and the scanner of `q` are executed path by
  path and agree with `mrSel`; the multiplication is `mul_triple`
  (`MillerRabinMul.lean`); the comparison loop is `cmpStep` and the update
  of `st` is `mrVerdict`; so one iteration of the main loop entered with
  `st = 0` is `mrStep` (`step_triple`), and an iteration entered with
  `st ≠ 0` does nothing, as `mrStep` does;
* the main loop runs `ops = 64n + k` iterations (u32 arithmetic, as in the
  model), a count that depends on the word `k` of memory; the loads of
  `q`, whose index `wi` is a variable, stay in the record because the
  scanner takes at most one bit per odd iteration below `bend ≤ 64n + 1`
  (`Job.scan`);
* the last statement stores 1 or 0 in `v[tx]`.

Line numbers refer to `src/math/big/_gen/kernels/millerrabin.go`. -/
namespace Kern.MillerRabin
open Arith.Mont (Limbs upd Slot Slots Scan Sel MulFn mulStep scanStep ScanInv mrInitStep mrSel
  cmpStep mrVerdict mrStep MrSt millerRabin)
open Kern.Mont Ast.MillerRabin
open Kern.MontExp (put)
open Kern.MontExp.Job (mulStep_get)

/-! ### The model's steps -/

/-- An iteration entered with `st = 0`: select, multiply if `act ≠ 0`,
    compare. -/
theorem mrStep_run {f : MulFn} {q fl : Limbs} {n : Nat} {vbm1 vbend vo : U32} {g : MrSt}
    (hst : g.st = 0) :
    mrStep f q fl n vbm1 vbend vo g =
      ⟨if (mrSel q vbend vo g.sc).act ≠ 0 then
          mulStep f (mrSel q vbend vo g.sc).pa (mrSel q vbend vo g.sc).pb
            (mrSel q vbend vo g.sc).pd g.sl
        else g.sl,
       (mrSel q vbend vo g.sc).sc,
       mrVerdict fl n vbm1 vo
        (if (mrSel q vbend vo g.sc).act ≠ 0 then
          mulStep f (mrSel q vbend vo g.sc).pa (mrSel q vbend vo g.sc).pb
            (mrSel q vbend vo g.sc).pd g.sl
        else g.sl) 0⟩ :=
  Arith.Mont.mrStep_of_sel f fl n vbm1 hst rfl

/-- The scanner moves only on the odd iterations below `bend`. -/
theorem mrSel_sc (q : Limbs) (vbend vo : U32) (sc : Scan) :
    (mrSel q vbend vo sc).sc =
      if ¬ vo = 0 ∧ vo < vbend ∧ vo &&& 1 = 1 then scanStep q sc else sc := by
  unfold mrSel
  by_cases h1 : vo = 0
  · rw [ite_eq_left h1, ite_eq_right (fun h : ¬ vo = 0 ∧ _ => h.1 h1)]
  · rw [ite_eq_right h1]
    by_cases h2 : vo < vbend
    · rw [ite_eq_left h2]
      by_cases h3 : vo &&& 1 = 1
      · rw [ite_eq_left h3, ite_eq_left ⟨h1, h2, h3⟩]
      · rw [ite_eq_right h3, ite_eq_right (fun h : _ ∧ _ ∧ _ => h3 h.2.2)]
    · rw [ite_eq_right h2, ite_eq_right (fun h : _ ∧ _ ∧ _ => h2 h.2.1)]

/-- ... and only while the round is running. -/
theorem mrStep_sc (f : MulFn) (q fl : Limbs) (n : Nat) (vbm1 vbend vo : U32) (g : MrSt) :
    (mrStep f q fl n vbm1 vbend vo g).sc =
      if g.st = 0 ∧ ¬ vo = 0 ∧ vo < vbend ∧ vo &&& 1 = 1 then scanStep q g.sc else g.sc := by
  by_cases h : g.st = 0
  · rw [mrStep_run h]
    show (mrSel q vbend vo g.sc).sc = _
    rw [mrSel_sc]
    by_cases h' : ¬ vo = 0 ∧ vo < vbend ∧ vo &&& 1 = 1
    · rw [ite_eq_left h', ite_eq_left ⟨h, h'⟩]
    · rw [ite_eq_right h', ite_eq_right (fun x : _ ∧ _ => h' x.2)]
  · rw [Arith.Mont.mrStep_done f q fl n vbm1 vbend vo h, ite_eq_right (fun x : _ ∧ _ => h x.1)]

namespace Job
variable {J : Job}

/-! ### The model's main loop -/

/-- The scratch after the set-up loop. -/
def init (J : Job) : Slots :=
  (Arith.Mont.loop (mrInitStep J.X J.RR J.F J.M) 0 J.N (J.sl0, 0)).1

/-- The model's main loop after `j` iterations. -/
def run (J : Job) (j : Nat) : MrSt :=
  Arith.Mont.loop
    (fun r g => mrStep J.mm J.Q J.F J.N (J.cn * 64) (J.cn * 64 + 1) (BitVec.ofNat 32 r) g) 0 j
    ⟨J.init, ⟨J.cn, 0, 0, 0⟩, 0⟩

theorem run_zero : J.run 0 = ⟨J.init, ⟨J.cn, 0, 0, 0⟩, 0⟩ := rfl

theorem run_succ (j : Nat) :
    J.run (j + 1) =
      mrStep J.mm J.Q J.F J.N (J.cn * 64) (J.cn * 64 + 1) (BitVec.ofNat 32 j) (J.run j) := by
  unfold run; rw [loop_succ, Nat.zero_add]

/-- The model's verdict is the status after `ops = 64n + k` iterations. -/
theorem verdict_eq : J.verdict = if (J.run (J.cn * 64 + J.ck).toNat).st = 1 then 1 else 0 := by
  unfold verdict millerRabin run init
  simp only [ofNat_N]

/-- `bend = 64n + 1` in u32 arithmetic is at most that number. -/
theorem bend_le (J : Job) : (J.cn * 64 + 1).toNat ≤ 64 * J.N + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul]
  show (J.N * 64 % 2^32 + 1) % 2^32 ≤ _
  have h1 := Nat.mod_le (J.N * 64 % 2^32 + 1) (2^32)
  have h2 := Nat.mod_le (J.N * 64) (2^32)
  omega

/-- Before iteration `j` the scanner has `rem ≤ 32n` bits of `q` left, and
    has taken at most one bit per odd iteration: `32n - ⌊j/2⌋ ≤ rem`. -/
theorem scan (J : Job) (j : Nat) (hj : j ≤ 2^32) :
    ∃ rem, ScanInv J.Q (J.run j).sc rem ∧ rem ≤ 32 * J.N ∧ 32 * J.N ≤ rem + j / 2 := by
  induction j with
  | zero =>
    refine ⟨32 * J.N, ⟨?_, ?_, ?_⟩, Nat.le_refl _, by omega⟩
    · show (0 : U32).toNat < 32; decide
    · show 32 * J.N + 0 = 32 * J.N; omega
    · intro h; exact absurd h (by show ¬ 0 < (0 : U32).toNat; decide)
  | succ j ih =>
    obtain ⟨rem, hinv, hle, hge⟩ := ih (by omega)
    have hj32 : j < 2^32 := by omega
    rw [run_succ, mrStep_sc]
    by_cases hc : (J.run j).st = 0 ∧ ¬ BitVec.ofNat 32 j = 0 ∧
        BitVec.ofNat 32 j < J.cn * 64 + 1 ∧ BitVec.ofNat 32 j &&& 1 = 1
    · rw [ite_eq_left hc]
      obtain ⟨_, _, c2, c3⟩ := hc
      rw [Arith.Mont.ofNat_lt_iff hj32] at c2
      have c3' := congrArg BitVec.toNat c3
      rw [Arith.Mont.ofNat_and_one hj32] at c3'
      have c3'' : j % 2 = 1 := c3'
      have hb := J.bend_le
      obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 1 := ⟨rem - 1, by omega⟩
      exact ⟨r', (Arith.Mont.scanStep_inv (e := J.N) hinv (by omega)).1, by omega, by omega⟩
    · rw [ite_eq_right hc]
      exact ⟨rem, hinv, hle, by omega⟩

/-! ### Operand selection and the scanner (lines 105-131) -/

/-- Lines 109-131: choose the operands of this iteration. -/
def selCode : Stmt :=
  .ifElse .w32 .eq (.var «o») (.lit 0) (
    .assign .w32 «pa» (.var «xo») ;;
    .assign .w32 «pb» (.var «yo») ;;
    .assign .w32 «pd» (.var «xo»)
  ) (
    .ifThen .w32 .lt (.var «o») (.var «bend») (
      .bin .w32 «par» .and (.var «o») (.lit 1) ;;
      .ifElse .w32 .eq (.var «par») (.lit 1) (
        .ifThen .w32 .eq (.var «nb») (.lit 0) (
          .bin .w32 «wi» .sub (.var «wi») (.lit 1) ;;
          .bin .w32 «ix» .add (.var «qo») (.var «wi») ;;
          .load «ew» «c» (.var «ix») ;;
          .assign .w32 «nb» (.lit 32)
        ) ;;
        .shift .w32 «top» .shr (.var «ew») 31 ;;
        .shift .w32 «ew» .shl (.var «ew») 1 ;;
        .bin .w32 «nb» .sub (.var «nb») (.lit 1)
      ) (
        .assign .w32 «pb» (.var «xo») ;;
        .assign .w32 «act» (.var «top»)
      )
    )
  )

/-! ### The comparison and the status (lines 222-254) -/

/-- Lines 226-237, the body of the comparison loop. -/
def cmpBody : Stmt :=
  .bin .w32 «ix» .add (.var «ao») (.var «j6») ;;
  .load «w» «s» (.var «ix») ;;
  .bin .w32 «ix» .add (.var «fo») (.var «j6») ;;
  .load «u» «c» (.var «ix») ;;
  .ifThen .w32 .ne (.var «w») (.var «u») (
    .assign .w32 «e1» (.lit 0)
  ) ;;
  .bin .w32 «ix» .add (.var «no») (.var «j6») ;;
  .load «u» «s» (.var «ix») ;;
  .ifThen .w32 .ne (.var «w») (.var «u») (
    .assign .w32 «e2» (.lit 0)
  )

/-- The comparison loop iterates `cmpStep` on (`e1`, `e2`): it compares
    slot `A` with `R mod N` of the record and with slot `NM1`. -/
theorem cmp_loop (ok : J.Ok) (vo vops vbend vbm1 : U32) (q : Sel) (S : Slots) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ σ.v32 «e1» = 1 ∧ σ.v32 «e2» = 1 ∧
        J.Mem S.get S.T σ.mem)
      (.loop «j6» (.var «zero») (.var «n») cmpBody)
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
        σ.v32 «e1» = (Arith.Mont.loop (cmpStep S.A J.F S.Z) 0 J.N (1, 1)).1 ∧
        σ.v32 «e2» = (Arith.Mont.loop (cmpStep S.A J.F S.Z) 0 J.N (1, 1)).2 ∧
        J.Mem S.get S.T σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
      σ.v32 «j6» = BitVec.ofNat 32 j ∧
      σ.v32 «e1» = (Arith.Mont.loop (cmpStep S.A J.F S.Z) 0 j (1, 1)).1 ∧
      σ.v32 «e2» = (Arith.Mont.loop (cmpStep S.A J.F S.Z) 0 j (1, 1)).2 ∧
      J.Mem S.get S.T σ.mem) 0 J.N ?_ ?_ ?_ ?_
  · intro σ ⟨hV, h1, h2, hm⟩
    mstep [hV, hV.fixed.hzero, h1, h2, hm]
    rfl
  · intro j σ hj ⟨hV, hjv, _⟩
    mstep [hV.fixed.hn, hjv, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hV, hjv, h1, h2, hm⟩
    have hA : σ.mem (J.env.addr «s» (J.off .A + BitVec.ofNat 32 j)) = S.A j := hm.slot .A j hj
    have hZ : σ.mem (J.env.addr «s» (J.off .Z + BitVec.ofNat 32 j)) = S.Z j := hm.slot .Z j hj
    rcases Classical.propComplete (S.A j = J.F j) with d1 | d1 <;>
      rcases Classical.propComplete (S.A j = S.Z j) with d2 | d2 <;>
      mstep [cmpBody, hV, hV.fixed.hao, hV.fixed.hfo, hV.fixed.hno, hjv, h1, h2, hm, hA, hZ,
        hm.readF ok hj, ok.inbG .A hj, rdG .A hj, ok.inbF hj, rdF hj, ok.inbG .Z hj, rdG .Z hj,
        cmpStep, d1, d2, true_implies, false_implies, not_true_eq_false, and_self]
  · intro σ ⟨hV, hjv, h1, h2, hm⟩
    exact ⟨hV, h1, h2, hm⟩

/-- Lines 238-254: the new status from `e1` and `e2`. -/
def stCode : Stmt :=
  .ifElse .w32 .eq (.var «o») (.var «bm1») (
    .ifThen .w32 .eq (.var «e1») (.lit 1) (
      .assign .w32 «st» (.lit 1)
    ) ;;
    .ifThen .w32 .eq (.var «e2») (.lit 1) (
      .assign .w32 «st» (.lit 1)
    )
  ) (
    .ifThen .w32 .eq (.var «e1») (.lit 1) (
      .assign .w32 «st» (.lit 2)
    ) ;;
    .ifThen .w32 .eq (.var «e2») (.lit 1) (
      .assign .w32 «st» (.lit 1)
    )
  )

/-- Lines 223-254, the comparison of an iteration `o ≥ bm1`. -/
def verdictCode : Stmt :=
  .assign .w32 «e1» (.lit 1) ;;
  .assign .w32 «e2» (.lit 1) ;;
  .loop «j6» (.var «zero») (.var «n») cmpBody ;;
  stCode

/-- Lines 222-254: after the multiplication of a running iteration, the
    status becomes `mrVerdict` of the scratch `S`. -/
theorem verdict_triple (ok : J.Ok) (vo vops vbend vbm1 : U32) (q : Sel) (S : Slots) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ J.Mem S.get S.T σ.mem)
      (.ifThen .w32 .ge (.var «o») (.var «bm1») verdictCode)
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «o» = vo ∧ σ.v32 «ops» = vops ∧ σ.v32 «bend» = vbend ∧
        σ.v32 «bm1» = vbm1 ∧ σ.v32 «wi» = q.sc.wi ∧ σ.v32 «nb» = q.sc.nb ∧
        σ.v32 «ew» = q.sc.ew ∧ σ.v32 «top» = q.sc.top ∧
        σ.v32 «st» = mrVerdict J.F J.N vbm1 vo S 0 ∧ J.Mem S.get S.T σ.mem) := by
  by_cases hge : vbm1 ≤ vo
  · refine Triple.ifThen ?_ ?_
    · refine Triple.peel 2 ?_ (Triple.seq (cmp_loop ok vo vops vbend vbm1 q S) (Triple.block ?_))
      · intro σ ⟨⟨hV, hm⟩, _⟩
        mstep [verdictCode, hV, hm]
      · intro σ ⟨hV, h1, h2, hm⟩
        rcases Classical.propComplete (vo = vbm1) with d0 | d0 <;>
          rcases Classical.propComplete
            ((Arith.Mont.loop (cmpStep S.A J.F S.Z) 0 J.N (1, 1)).1 = 1) with d1 | d1 <;>
          rcases Classical.propComplete
            ((Arith.Mont.loop (cmpStep S.A J.F S.Z) 0 J.N (1, 1)).2 = 1) with d2 | d2 <;>
          mstep [stCode, mrVerdict, hge, hV.fixed, hV.ho, hV.hops, hV.hbend, hV.hbm1, hV.hwi,
            hV.hnb, hV.hew, hV.htop, hV.hst, h1, h2, d0, d1, d2, hm, true_implies, false_implies,
            implies_true, not_true_eq_false, and_self]
    · intro σ ⟨hV, hm⟩ hc
      simp only [Opd.eval_var32, hV.ho, hV.hbm1, cmp_ge_false] at hc
      exact absurd hge hc
  · rw [Arith.Mont.mrVerdict_lt J.F J.N S 0 hge]
    refine Triple.ifThen ?_ ?_
    · intro σ ⟨⟨hV, hm⟩, hc⟩
      simp only [Opd.eval_var32, hV.ho, hV.hbm1, cmp_ge_true] at hc
      exact absurd hc hge
    · intro σ ⟨hV, hm⟩ _
      exact ⟨hV.fixed, hV.ho, hV.hops, hV.hbend, hV.hbm1, hV.hwi, hV.hnb, hV.hew, hV.htop,
        hV.hst, hm⟩

/-! ### The main loop (lines 103-256) -/

/-- Lines 105-255, an iteration of the main loop entered with `st = 0`. -/
def stepCode : Stmt :=
  .assign .w32 «act» (.lit 1) ;;
  .assign .w32 «pa» (.var «ao») ;;
  .assign .w32 «pb» (.var «ao») ;;
  .assign .w32 «pd» (.var «ao») ;;
  selCode ;;
  .ifThen .w32 .ne (.var «act») (.lit 0) mulCode ;;
  .ifThen .w32 .ge (.var «o») (.var «bm1») verdictCode

/-- One iteration of the main loop entered with `st = 0` is `mrStep` on the
    scratch, the scanner and the status. `hscan`: if this iteration loads a
    word of `q`, its index `wi - 1` is inside `q`. -/
theorem step_triple (ok : J.Ok) (vo vops vbend vbm1 : U32) (g : MrSt) (hst : g.st = 0)
    (hscan : ¬ vo = 0 → vo < vbend → vo &&& 1 = 1 → g.sc.nb = 0 →
      1 ≤ g.sc.wi.toNat ∧ g.sc.wi.toNat ≤ J.N) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «o» = vo ∧ σ.v32 «ops» = vops ∧ σ.v32 «bend» = vbend ∧
        σ.v32 «bm1» = vbm1 ∧ σ.v32 «wi» = g.sc.wi ∧ σ.v32 «nb» = g.sc.nb ∧
        σ.v32 «ew» = g.sc.ew ∧ σ.v32 «top» = g.sc.top ∧ σ.v32 «st» = 0 ∧
        J.Mem g.sl.get g.sl.T σ.mem)
      stepCode
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «o» = vo ∧ σ.v32 «ops» = vops ∧ σ.v32 «bend» = vbend ∧
        σ.v32 «bm1» = vbm1 ∧
        σ.v32 «wi» = (mrStep J.mm J.Q J.F J.N vbm1 vbend vo g).sc.wi ∧
        σ.v32 «nb» = (mrStep J.mm J.Q J.F J.N vbm1 vbend vo g).sc.nb ∧
        σ.v32 «ew» = (mrStep J.mm J.Q J.F J.N vbm1 vbend vo g).sc.ew ∧
        σ.v32 «top» = (mrStep J.mm J.Q J.F J.N vbm1 vbend vo g).sc.top ∧
        σ.v32 «st» = (mrStep J.mm J.Q J.F J.N vbm1 vbend vo g).st ∧
        J.Mem (mrStep J.mm J.Q J.F J.N vbm1 vbend vo g).sl.get
          (mrStep J.mm J.Q J.F J.N vbm1 vbend vo g).sl.T σ.mem) := by
  rw [mrStep_run hst]
  refine Triple.peel 5 (M := fun σ => J.Fixed σ.v32 ∧ σ.v32 «o» = vo ∧ σ.v32 «ops» = vops ∧
    σ.v32 «bend» = vbend ∧ σ.v32 «bm1» = vbm1 ∧
    σ.v32 «pa» = J.off (mrSel J.Q vbend vo g.sc).pa ∧
    σ.v32 «pb» = J.off (mrSel J.Q vbend vo g.sc).pb ∧
    σ.v32 «pd» = J.off (mrSel J.Q vbend vo g.sc).pd ∧
    σ.v32 «wi» = (mrSel J.Q vbend vo g.sc).sc.wi ∧ σ.v32 «nb» = (mrSel J.Q vbend vo g.sc).sc.nb ∧
    σ.v32 «ew» = (mrSel J.Q vbend vo g.sc).sc.ew ∧
    σ.v32 «top» = (mrSel J.Q vbend vo g.sc).sc.top ∧ σ.v32 «st» = 0 ∧
    σ.v32 «act» = (mrSel J.Q vbend vo g.sc).act ∧ J.Mem g.sl.get g.sl.T σ.mem) ?_
    (Triple.seq ?_ (verdict_triple ok vo vops vbend vbm1 (mrSel J.Q vbend vo g.sc) _))
  · -- the selection, one path at a time
    intro σ ⟨hF, ho, hops, hbend, hbm1, hwi, hnb, hew, htop, hs, hm⟩
    by_cases h1 : vo = 0
    · mstep [stepCode, selCode, hF, hF.hxo, hF.hyo, hF.hao, ho, hops, hbend, hbm1, hwi, hnb,
        hew, htop, hs, hm, eq_true h1, mrSel, true_implies, false_implies, not_true_eq_false,
        and_self]
    · by_cases h2 : vo < vbend
      · by_cases h3 : vo &&& 1 = 1
        · by_cases h4 : g.sc.nb = 0
          · obtain ⟨hw1, hw2⟩ := hscan h1 h2 h3 h4
            have hj : (g.sc.wi - 1).toNat < J.N := by
              have := g.sc.wi.isLt
              rw [BitVec.toNat_sub, toNat_1]; omega
            have e : J.rq + (g.sc.wi - 1) = J.rq + BitVec.ofNat 32 (g.sc.wi - 1).toNat := by
              rw [ofNat_toNat]
            have hb : (J.rq + (g.sc.wi - 1)).toNat < J.env.len «c» := by
              rw [e]; exact ok.inbQ (by omega)
            have hr : J.Rd (J.env.addr «c» (J.rq + (g.sc.wi - 1))) := by
              rw [e]; exact rdQ (by omega)
            have hv : σ.mem (J.env.addr «c» (J.rq + (g.sc.wi - 1))) =
                J.Q (g.sc.wi - 1).toNat := by
              rw [e]; exact hm.readQ ok hj
            mstep [stepCode, selCode, hF, hF.hxo, hF.hyo, hF.hao, hF.hqo, ho, hops, hbend, hbm1,
              hwi, hnb, hew, htop, hs, hm, h1, h2, eq_true h3, eq_true h4, hb, hr, hv, mrSel,
              scanStep, true_implies, false_implies, not_true_eq_false, and_self]
          · mstep [stepCode, selCode, hF, hF.hxo, hF.hyo, hF.hao, hF.hqo, ho, hops, hbend, hbm1,
              hwi, hnb, hew, htop, hs, hm, h1, h2, eq_true h3, h4, mrSel, scanStep, true_implies,
              false_implies, not_true_eq_false, and_self]
        · mstep [stepCode, selCode, hF, hF.hxo, hF.hyo, hF.hao, ho, hops, hbend, hbm1, hwi, hnb,
            hew, htop, hs, hm, h1, h2, h3, mrSel, true_implies, false_implies,
            not_true_eq_false, and_self]
      · mstep [stepCode, selCode, hF, hF.hxo, hF.hyo, hF.hao, ho, hops, hbend, hbm1, hwi, hnb,
          hew, htop, hs, hm, h1, h2, mrSel, true_implies, false_implies, not_true_eq_false,
          and_self]
  -- the multiplication, if `act != 0`
  by_cases hact : (mrSel J.Q vbend vo g.sc).act = 0
  · rw [ite_eq_right (fun h : (mrSel J.Q vbend vo g.sc).act ≠ 0 => h hact)]
    refine Triple.ifThen ?_ ?_
    · intro σ ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hA, _⟩, hc⟩
      simp only [Opd.eval_var32, Opd.eval_lit, cmp_ne_true] at hc
      exact absurd (hA.trans hact) hc
    · intro σ ⟨hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, hm⟩ _
      exact ⟨⟨hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hm⟩
  · rw [ite_eq_left hact]
    refine Triple.ifThen ?_ ?_
    · refine ((mul_triple ok vo vops vbend vbm1 (mrSel J.Q vbend vo g.sc) g.sl.get g.sl.T).pre
        ?_).post ?_
      · intro σ ⟨⟨hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, hm⟩, _⟩
        exact ⟨⟨hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hm⟩
      · intro σ ⟨hV, hm⟩
        refine ⟨hV, ?_⟩
        rw [mulStep_get]; exact hm
    · intro σ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hA, _⟩ hc
      simp only [Opd.eval_var32, Opd.eval_lit, cmp_ne_false] at hc
      exact absurd (hA.symm.trans hc) hact

/-- Lines 104-255, the body of the main loop. -/
def loopBody : Stmt := .ifThen .w32 .eq (.var «st») (.lit 0) stepCode

/-- The main loop iterates `mrStep`, `ops = 64n + k` times in u32
    arithmetic. -/
theorem main_loop (ok : J.Ok) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «ops» = J.cn * 64 + J.ck ∧
        σ.v32 «bend» = J.cn * 64 + 1 ∧ σ.v32 «bm1» = J.cn * 64 ∧ σ.v32 «wi» = J.cn ∧
        σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧ σ.v32 «top» = 0 ∧ σ.v32 «st» = 0 ∧
        J.Mem J.init.get J.init.T σ.mem)
      (.loop «o» (.var «zero») (.var «ops») loopBody)
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «st» = (J.run (J.cn * 64 + J.ck).toNat).st ∧
        J.Mem (J.run (J.cn * 64 + J.ck).toNat).sl.get (J.run (J.cn * 64 + J.ck).toNat).sl.T
          σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Fixed σ.v32 ∧ σ.v32 «o» = BitVec.ofNat 32 j ∧
      σ.v32 «ops» = J.cn * 64 + J.ck ∧ σ.v32 «bend» = J.cn * 64 + 1 ∧
      σ.v32 «bm1» = J.cn * 64 ∧ σ.v32 «wi» = (J.run j).sc.wi ∧ σ.v32 «nb» = (J.run j).sc.nb ∧
      σ.v32 «ew» = (J.run j).sc.ew ∧ σ.v32 «top» = (J.run j).sc.top ∧
      σ.v32 «st» = (J.run j).st ∧
      J.Mem (J.run j).sl.get (J.run j).sl.T σ.mem) 0 (J.cn * 64 + J.ck).toNat ?_ ?_ ?_ ?_
  · intro σ ⟨hF, h1, h2, h3, h4, h5, h6, h7, h8, hm⟩
    mstep [hF, hF.hzero, h1, h2, h3, h4, h5, h6, h7, h8, run_zero, hm]
    rfl
  · intro j σ hj ⟨hF, ho, h1, _⟩
    mstep [ho, h1]
    have := (J.cn * 64 + J.ck).isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  · intro j hj
    have hj32 : j < 2^32 := by have := (J.cn * 64 + J.ck).isLt; omega
    by_cases hst : (J.run j).st = 0
    · -- the round is running: one `mrStep`
      refine Triple.ifThen ?_ ?_
      · refine ((step_triple ok (BitVec.ofNat 32 j) (J.cn * 64 + J.ck) (J.cn * 64 + 1)
          (J.cn * 64) (J.run j) hst ?_).pre ?_).post ?_
        · intro _ c2 c3 c4
          rw [Arith.Mont.ofNat_lt_iff hj32] at c2
          have c3' := congrArg BitVec.toNat c3
          rw [Arith.Mont.ofNat_and_one hj32] at c3'
          have c3'' : j % 2 = 1 := c3'
          have hb := J.bend_le
          obtain ⟨rem, ⟨_, hrem, _⟩, hle, hge⟩ := J.scan j (by omega)
          have c4' : (J.run j).sc.nb.toNat = 0 := by rw [c4]; rfl
          omega
        · intro σ ⟨⟨hF, ho, h1, h2, h3, h4, h5, h6, h7, h8, hm⟩, _⟩
          exact ⟨hF, ho, h1, h2, h3, h4, h5, h6, h7, h8.trans hst, hm⟩
        · intro σ ⟨hF, ho, h1, h2, h3, h4, h5, h6, h7, h8, hm⟩
          mstep [hF, ho, h1, h2, h3, h4, h5, h6, h7, h8, run_succ, hm]
      · intro σ ⟨_, _, _, _, _, _, _, _, _, h8, _⟩ hc
        simp only [Opd.eval_var32, Opd.eval_lit, cmp_eq_false] at hc
        exact absurd (h8.trans hst) hc
    · -- the round is over: nothing happens
      have e : J.run (j + 1) = J.run j := by
        rw [run_succ, Arith.Mont.mrStep_done J.mm J.Q J.F J.N _ _ _ hst]
      refine Triple.ifThen ?_ ?_
      · intro σ ⟨⟨_, _, _, _, _, _, _, _, _, h8, _⟩, hc⟩
        simp only [Opd.eval_var32, Opd.eval_lit, cmp_eq_true] at hc
        exact absurd (h8.symm.trans hc) hst
      · intro σ ⟨hF, ho, h1, h2, h3, h4, h5, h6, h7, h8, hm⟩ _
        rw [e]
        mstep [hF, ho, h1, h2, h3, h4, h5, h6, h7, h8, hm]
  · intro σ ⟨hF, _, _, _, _, _, _, _, _, h8, hm⟩
    exact ⟨hF, h8, hm⟩

/-! ### Set-up (lines 74-102) -/

private theorem mem_congr {G G' : Slot → Limbs} {T : Limbs} {μ : Memory} (e : G = G')
    (h : J.Mem G T μ) : J.Mem G' T μ := e ▸ h

theorem sl0_get : J.sl0.get = J.G0 := by funext r; cases r <;> rfl

/-- The four stores of one iteration of the set-up loop. -/
theorem Mem.initStep (ok : J.Ok) {S : Slots} {μ : Memory} (h : J.Mem S.get S.T μ) {j : Nat}
    (hj : j < J.N) (x r f m : Limbs) (b : U64) :
    J.Mem (mrInitStep x r f m j (S, b)).1.get (mrInitStep x r f m j (S, b)).1.T
      (update (update (update (update μ (J.env.addr «s» (J.off .X + BitVec.ofNat 32 j)) (x j))
        (J.env.addr «s» (J.off .Y + BitVec.ofNat 32 j)) (r j))
        (J.env.addr «s» (J.off .A + BitVec.ofNat 32 j)) (f j))
        (J.env.addr «s» (J.off .Z + BitVec.ofNat 32 j))
        (((m j).setWidth 64 - (f j).setWidth 64 - b).setWidth 32)) :=
  mem_congr (by funext r; cases r <;> rfl)
    ((((h.storeG ok .X hj (x j)).storeG ok .Y hj (r j)).storeG ok .A hj (f j)).storeG ok .Z hj _)

/-- Lines 77-97, the body of the set-up loop. -/
def initBody : Stmt :=
  .bin .w32 «ix» .add (.var «po») (.var «j0») ;;
  .load «w» «p» (.var «ix») ;;
  .bin .w32 «ix» .add (.var «xo») (.var «j0») ;;
  .store «s» (.var «ix») (.var «w») ;;
  .bin .w32 «ix» .add (.var «ro») (.var «j0») ;;
  .load «w» «c» (.var «ix») ;;
  .bin .w32 «ix» .add (.var «yo») (.var «j0») ;;
  .store «s» (.var «ix») (.var «w») ;;
  .bin .w32 «ix» .add (.var «fo») (.var «j0») ;;
  .load «w» «c» (.var «ix») ;;
  .bin .w32 «ix» .add (.var «ao») (.var «j0») ;;
  .store «s» (.var «ix») (.var «w») ;;
  .widen «t» (.var «w») ;;
  .bin .w32 «ix» .add (.var «mo») (.var «j0») ;;
  .load «w» «c» (.var «ix») ;;
  .widen «pr» (.var «w») ;;
  .bin .w64 «pr» .sub (.var «pr») (.var «t») ;;
  .bin .w64 «pr» .sub (.var «pr») (.var «br») ;;
  .shift .w64 «br» .shr (.var «pr») 63 ;;
  .narrow «w» (.var «pr») ;;
  .bin .w32 «ix» .add (.var «no») (.var «j0») ;;
  .store «s» (.var «ix») (.var «w»)

/-- The set-up loop copies the base to `X`, `R² mod N` to `Y` and `R mod N`
    to `A`, and subtracts `R mod N` from `N` into `NM1` with the borrow
    chain `br`: it iterates `mrInitStep`. -/
theorem init_loop (ok : J.Ok) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧ σ.v32 «top» = 0 ∧
        σ.v32 «st» = 0 ∧ σ.v64 «br» = 0 ∧ J.Mem J.sl0.get J.sl0.T σ.mem)
      (.loop «j0» (.var «zero») (.var «n») initBody)
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧ σ.v32 «top» = 0 ∧
        σ.v32 «st» = 0 ∧ J.Mem J.init.get J.init.T σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Fixed σ.v32 ∧ σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧
      σ.v32 «top» = 0 ∧ σ.v32 «st» = 0 ∧ σ.v32 «j0» = BitVec.ofNat 32 j ∧
      σ.v64 «br» = (Arith.Mont.loop (mrInitStep J.X J.RR J.F J.M) 0 j (J.sl0, 0)).2 ∧
      J.Mem (Arith.Mont.loop (mrInitStep J.X J.RR J.F J.M) 0 j (J.sl0, 0)).1.get
        (Arith.Mont.loop (mrInitStep J.X J.RR J.F J.M) 0 j (J.sl0, 0)).1.T σ.mem) 0 J.N
      ?_ ?_ ?_ ?_
  · intro σ ⟨hF, h1, h2, h3, h4, hbr, hm⟩
    mstep [hF, hF.hzero, h1, h2, h3, h4, hbr, hm]
    rfl
  · intro j σ hj ⟨hF, _, _, _, _, hjv, _⟩
    mstep [hF.hn, hjv, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hF, h1, h2, h3, h4, hjv, hbr, hm⟩
    have hm1 := fun a => hm.storeG ok .X hj a
    have hm2 := fun a b => (hm1 a).storeG ok .Y hj b
    have hm3 := fun a b d => (hm2 a b).storeG ok .A hj d
    mstep [initBody, hF, hF.hpo, hF.hxo, hF.hro, hF.hyo, hF.hfo, hF.hao, hF.hmo, hF.hno, h1, h2,
      h3, h4, hjv, hbr, hm.readX ok hj, ok.inbX hj, rdX hj, ok.inbG .X hj, wrG .X hj,
      fun a => (hm1 a).readRR ok hj, ok.inbRR hj, rdRR hj, ok.inbG .Y hj, wrG .Y hj,
      fun a b => (hm2 a b).readF ok hj, ok.inbF hj, rdF hj, ok.inbG .A hj, wrG .A hj,
      fun a b d => (hm3 a b d).readM ok hj, ok.inbM hj, rdM hj, ok.inbG .Z hj, wrG .Z hj]
    exact ⟨rfl, hm.initStep ok hj J.X J.RR J.F J.M _⟩
  · intro σ ⟨hF, h1, h2, h3, h4, hjv, hbr, hm⟩
    exact ⟨hF, h1, h2, h3, h4, hm⟩

/-! ### The thread with a pair -/

/-- Lines 52-261: what a thread with a pair executes. -/
def active : Stmt :=
  .bin .w32 «pl» .add (.var «n») (.lit 1) ;;
  .bin .w32 «po» .mul (.var «tx») (.var «pl») ;;
  .load «ci» «p» (.var «po») ;;
  .bin .w32 «po» .add (.var «po») (.lit 1) ;;
  .bin .w32 «rl» .mul (.var «n») (.lit 4) ;;
  .bin .w32 «rl» .add (.var «rl») (.lit 2) ;;
  .bin .w32 «mo» .mul (.var «ci») (.var «rl») ;;
  .bin .w32 «ro» .add (.var «mo») (.var «n») ;;
  .bin .w32 «fo» .add (.var «ro») (.var «n») ;;
  .bin .w32 «qo» .add (.var «fo») (.var «n») ;;
  .bin .w32 «ix» .add (.var «qo») (.var «n») ;;
  .load «mp» «c» (.var «ix») ;;
  .bin .w32 «ix» .add (.var «ix») (.lit 1) ;;
  .load «kk» «c» (.var «ix») ;;
  .bin .w32 «sl» .mul (.var «n») (.lit 5) ;;
  .bin .w32 «sl» .add (.var «sl») (.lit 1) ;;
  .bin .w32 «xo» .mul (.var «tx») (.var «sl») ;;
  .bin .w32 «yo» .add (.var «xo») (.var «n») ;;
  .bin .w32 «no» .add (.var «yo») (.var «n») ;;
  .bin .w32 «ao» .add (.var «no») (.var «n») ;;
  .bin .w32 «to» .add (.var «ao») (.var «n») ;;
  .bin .w32 «tn» .add (.var «to») (.var «n») ;;
  .bin .w32 «te» .add (.var «tn») (.lit 1) ;;
  .assign .w64 «br» (.lit 0) ;;
  .loop «j0» (.var «zero») (.var «n») initBody ;;
  .bin .w32 «bm1» .mul (.var «n») (.lit 64) ;;
  .bin .w32 «bend» .add (.var «bm1») (.lit 1) ;;
  .bin .w32 «ops» .add (.var «bm1») (.var «kk») ;;
  .assign .w32 «wi» (.var «n») ;;
  .loop «o» (.var «zero») (.var «ops») loopBody ;;
  .ifElse .w32 .eq (.var «st») (.lit 1) (
    .store «v» (.var «tx») (.lit 1)
  ) (
    .store «v» (.var «tx») (.lit 0)
  )

/-- The guarded part of the body stores the model's verdict in `v[tx]` and
    changes nothing else outside the scratch. -/
theorem active_triple (ok : J.Ok) :
    Triple J.env J.Rd J.Wr
      (fun σ => σ.v32 «tx» = J.cx ∧ σ.v32 «n» = J.cn ∧ σ.v32 «zero» = 0 ∧ σ.v32 «one» = 1 ∧
        σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧ σ.v32 «top» = 0 ∧ σ.v32 «st» = 0 ∧ σ.mem = J.mem)
      active
      (fun σ => σ.mem (J.env.addr «v» J.cx) = J.verdict ∧
        ∀ x, ¬ J.Wr x → σ.mem x = J.mem x) := by
  refine Triple.peel 24 ?_ (Triple.seq (init_loop ok) (Triple.peel 4 ?_
    (Triple.seq (main_loop ok) (Triple.block ?_))))
  · -- the candidate number, the offsets, `mp` and `k`
    intro σ ⟨htx, hn, hzero, hone, hnb, hew, htop, hst, hmem⟩
    have hb0 : (J.cx * (J.cn + 1)).toNat < J.env.len «p» := ok.inbP0
    have hr0 : J.Rd (J.env.addr «p» (J.cx * (J.cn + 1))) := rdP0
    have hb1 : (J.mem (J.env.addr «p» (J.cx * (J.cn + 1))) * (J.cn * 4 + 2) + J.cn + J.cn +
        J.cn + J.cn).toNat < J.env.len «c» := by
      have := ok.inbQ (Nat.le_succ J.N); rwa [ofNat_N] at this
    have hr1 : J.Rd (J.env.addr «c» (J.mem (J.env.addr «p» (J.cx * (J.cn + 1))) *
        (J.cn * 4 + 2) + J.cn + J.cn + J.cn + J.cn)) := by
      have := rdQ (J := J) (Nat.le_succ J.N); rwa [ofNat_N] at this
    have hb2 : (J.mem (J.env.addr «p» (J.cx * (J.cn + 1))) * (J.cn * 4 + 2) + J.cn + J.cn +
        J.cn + J.cn + 1).toNat < J.env.len «c» := by
      have := ok.inbQ (Nat.le_refl (J.N + 1))
      rwa [← ofNat_succ, ofNat_N, ← BitVec.add_assoc] at this
    have hr2 : J.Rd (J.env.addr «c» (J.mem (J.env.addr «p» (J.cx * (J.cn + 1))) *
        (J.cn * 4 + 2) + J.cn + J.cn + J.cn + J.cn + 1)) := by
      have := rdQ (J := J) (Nat.le_refl (J.N + 1))
      rwa [← ofNat_succ, ofNat_N, ← BitVec.add_assoc] at this
    mstep [active, htx, hn, hzero, hone, hnb, hew, htop, hst, hmem, hb0, hr0, hb1, hr1, hb2, hr2]
    refine ⟨?_, ?_⟩
    · constructor <;>
        mstep [htx, hn, hzero, hone, hmem, Job.rp, Job.rx, Job.cand, Job.rm, Job.rr, Job.rf,
          Job.rq, Job.sx, Job.off, Job.sT, Job.cmp, Job.ck, ofNat_N]
      rw [← ofNat_succ, ofNat_N, ← BitVec.add_assoc]
    · rw [sl0_get]; exact Mem.init
  · -- the bounds `bm1`, `bend`, `ops` and the scanner's word index
    intro σ ⟨hF, hnb, hew, htop, hst, hm⟩
    mstep [hF, hF.hn, hF.hkk, hnb, hew, htop, hst, hm]
  · -- `v[tx] = 1` or `v[tx] = 0`
    intro σ ⟨hF, hst, hm⟩
    have hfr : ∀ (y : U32) (x : Addr), ¬ J.Wr x →
        update σ.mem (J.env.addr «v» J.cx) y x = J.mem x := by
      intro y x hx
      rw [update_other _ _ _ _ (fun e => hx (.inr e))]
      exact hm.frame x (fun hs => hx (.inl hs))
    rw [verdict_eq]
    rcases Classical.propComplete ((J.run (J.cn * 64 + J.ck).toNat).st = 1) with d | d
    · mstep [hF.htx, hst, d, ok.lenV, wrV, update_same, true_implies, false_implies,
        not_true_eq_false]
      exact hfr 1
    · mstep [hF.htx, hst, d, ok.lenV, wrV, update_same, true_implies, false_implies,
        not_true_eq_false]
      exact hfr 0

end Job

/-- **Source level.** Run the body of `MillerRabin` with coordinates `tx`,
    `ty` and parameters `n`, `pairs` from memory `J.mem`. If the thread has
    a pair (`ty = 0` and `tx < pairs`) and the layout contract `J.Ok` holds,
    the body terminates without a bounds fault, loads only `J.Rd` (its pair
    record, the candidate record the pair names and its scratch), stores
    only `J.Wr` (its scratch and `v[tx]`), and leaves a memory that differs
    from `J.mem` only there; `v[tx]` holds the word `millerRabin` computes,
    with the kernel's multiply step, on the limbs of the pair's base and
    of the candidate record (`J.verdict`). A thread without a pair
    terminates without touching memory. -/
theorem body_triple (J : Job) (vy vpairs : U32)
    (ok : vy = 0 → J.cx.toNat < vpairs.toNat → J.Ok) :
    Triple J.env (fun x => (vy = 0 ∧ J.cx.toNat < vpairs.toNat) ∧ J.Rd x)
      (fun x => (vy = 0 ∧ J.cx.toNat < vpairs.toNat) ∧ J.Wr x)
      (fun σ => σ.v32 «tx» = J.cx ∧ σ.v32 «ty» = vy ∧ σ.v32 «n» = J.cn ∧
        σ.v32 «pairs» = vpairs ∧ σ.mem = J.mem)
      body
      (fun σ =>
        (vy = 0 → J.cx.toNat < vpairs.toNat →
          σ.mem (J.env.addr «v» J.cx) = J.verdict ∧ ∀ x, ¬ J.Wr x → σ.mem x = J.mem x) ∧
        (¬ (vy = 0 ∧ J.cx.toNat < vpairs.toNat) → σ.mem = J.mem)) := by
  refine Triple.peel 45 (M := fun σ => σ.v32 «tx» = J.cx ∧ σ.v32 «ty» = vy ∧
    σ.v32 «n» = J.cn ∧ σ.v32 «pairs» = vpairs ∧ σ.v32 «zero» = 0 ∧ σ.v32 «one» = 1 ∧
    σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧ σ.v32 «top» = 0 ∧ σ.v32 «st» = 0 ∧ σ.mem = J.mem) ?_
    (Triple.ifThen (Triple.ifThen ?_ ?_) ?_)
  · intro σ ⟨htx, hty, hn, hpairs, hmem⟩
    mstep [body, htx, hty, hn, hpairs, hmem]
  · -- the thread has a pair
    intro σ ⟨⟨⟨htx, hty, hn, hpairs, hzero, hone, hnb, hew, htop, hst, hmem⟩, c1⟩, c2⟩
    have hy : vy = 0 := by simpa [Cmp.eval, hty] using c1
    have hx : J.cx.toNat < vpairs.toNat := by simpa [Cmp.eval, htx, hpairs] using c2
    obtain ⟨tr, σ', hr, hw, hq⟩ :=
      Job.active_triple (ok hy hx) σ ⟨htx, hn, hzero, hone, hnb, hew, htop, hst, hmem⟩
    exact ⟨tr, σ', hr, hw.mono (fun _ h => ⟨⟨hy, hx⟩, h⟩) (fun _ h => ⟨⟨hy, hx⟩, h⟩),
      fun _ _ => hq, fun h => absurd ⟨hy, hx⟩ h⟩
  · -- `tx` is not a pair
    intro σ ⟨⟨htx, hty, hn, hpairs, hzero, hone, hnb, hew, htop, hst, hmem⟩, _⟩ c2
    have : ¬ J.cx.toNat < vpairs.toNat := by simpa [Cmp.eval, htx, hpairs] using c2
    exact ⟨fun _ h => absurd h this, fun _ => hmem⟩
  · -- `ty` is not row 0
    intro σ ⟨htx, hty, hn, hpairs, hzero, hone, hnb, hew, htop, hst, hmem⟩ c1
    have : ¬ vy = 0 := by simpa [Cmp.eval, hty] using c1
    exact ⟨fun h _ => absurd h this, fun _ => hmem⟩

end Kern.MillerRabin
