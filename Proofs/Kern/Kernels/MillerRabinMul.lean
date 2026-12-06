import Proofs.Kern.Kernels.MillerRabinMem

/-! The Montgomery multiplication inlined in `MillerRabin` (lines 133-220
of `src/math/big/_gen/kernels/millerrabin.go`).

The statements are those of `MontExp`'s multiplication
(`MontExpBody.lean`) with this kernel's variable and buffer numbers, and
the proof is the same: operands in slots `q.pa` and `q.pb` of the scratch,
destination slot `q.pd`, accumulator `T`, modulus in the candidate record.
`Job.mul_triple`: the block is the kernel's multiply step `J.mm`
(`montMulCore` with the candidate's `N` and `mp`) on the selected slots. The
operands are read before the destination is written, so the destination
may be an operand. -/
namespace Kern.MillerRabin
open Arith.Mont (Limbs upd macStep macPhase redStep redPhase outerStep subStep finish montMulCore
  Slot Slots Scan Sel MulFn)
open Kern.Mont Ast.MillerRabin
open Kern.MontExp (put put_same put_put put_self)

namespace Job
variable {J : Job}

section Mul
variable (ok : J.Ok) (vo vops vbend vbm1 : U32) (q : Sel) (G : Slot → Limbs)
include ok

/-- Lines 142-153, the body of the multiply-accumulate loop. -/
def macBody : Stmt :=
  .bin .w32 «ix» .add (.var «pa») (.var «j2») ;;
  .load «w» «s» (.var «ix») ;;
  .widen «pr» (.var «w») ;;
  .bin .w64 «pr» .mul (.var «pr») (.var «bw») ;;
  .bin .w32 «ix» .add (.var «to») (.var «j2») ;;
  .load «w» «s» (.var «ix») ;;
  .widen «t» (.var «w») ;;
  .bin .w64 «pr» .add (.var «pr») (.var «t») ;;
  .bin .w64 «pr» .add (.var «pr») (.var «cy») ;;
  .narrow «w» (.var «pr») ;;
  .store «s» (.var «ix») (.var «w») ;;
  .shift .w64 «cy» .shr (.var «pr») 32

/-- The multiply-accumulate loop iterates `macStep` on (accumulator, `cy`). -/
theorem mac_loop (T : Limbs) (vbw : U64) (vi : U32) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «bw» = vbw ∧
        σ.v64 «cy» = 0 ∧ J.Mem G T σ.mem)
      (.loop «j2» (.var «zero») (.var «n») macBody)
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «bw» = vbw ∧
        σ.v64 «cy» = (Arith.Mont.loop (macStep (G q.pa) vbw) 0 J.N (T, 0)).2 ∧
        J.Mem G (Arith.Mont.loop (macStep (G q.pa) vbw) 0 J.N (T, 0)).1 σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ σ.v32 «i» = vi ∧
      σ.v64 «bw» = vbw ∧ σ.v32 «j2» = BitVec.ofNat 32 j ∧
      σ.v64 «cy» = (Arith.Mont.loop (macStep (G q.pa) vbw) 0 j (T, 0)).2 ∧
      J.Mem G (Arith.Mont.loop (macStep (G q.pa) vbw) 0 j (T, 0)).1 σ.mem) 0 J.N ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hi, hbw, hc, hm⟩
    mrstep [hV, hV.fixed.hzero, hi, hbw, hc, hm]
    rfl
  · intro j σ hj ⟨hV, hi, hbw, hjv, hc, hm⟩
    mrstep [hV.fixed.hn, hjv, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hV, hi, hbw, hjv, hc, hm⟩
    mrstep [macBody, hV, hV.hpa, hV.fixed.hto, hi, hbw, hjv, hc, hm.slot q.pa j hj,
      hm.acc j (Nat.le_of_lt hj), ok.inbG q.pa hj, rdG q.pa hj, ok.inbT (Nat.le_of_lt hj),
      rdT (Nat.le_of_lt hj), wrT (Nat.le_of_lt hj), macStep]
    exact hm.storeT ok (Nat.le_of_lt hj) _
  · intro σ ⟨hV, hi, hbw, hjv, hc, hm⟩
    exact ⟨hV, hi, hbw, hc, hm⟩

/-- Lines 171-183, the body of the reduction loop. -/
def redBody : Stmt :=
  .bin .w32 «ix» .add (.var «mo») (.var «j3») ;;
  .load «w» «c» (.var «ix») ;;
  .widen «pr» (.var «w») ;;
  .bin .w64 «pr» .mul (.var «pr») (.var «uw») ;;
  .bin .w32 «ix» .add (.var «to») (.var «j3») ;;
  .load «w» «s» (.var «ix») ;;
  .widen «t» (.var «w») ;;
  .bin .w64 «pr» .add (.var «pr») (.var «t») ;;
  .bin .w64 «pr» .add (.var «pr») (.var «cy») ;;
  .bin .w32 «ix» .sub (.var «ix») (.lit 1) ;;
  .narrow «w» (.var «pr») ;;
  .store «s» (.var «ix») (.var «w») ;;
  .shift .w64 «cy» .shr (.var «pr») 32

/-- The reduction loop iterates `redStep` on (accumulator, `cy`), for
    `j3 = 1 .. n-1`. -/
theorem red_loop (hN : 1 ≤ J.N) (T : Limbs) (vuw vth c0 : U64) (vi : U32) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «uw» = vuw ∧
        σ.v64 «th» = vth ∧ σ.v64 «cy» = c0 ∧ J.Mem G T σ.mem)
      (.loop «j3» (.var «one») (.var «n») redBody)
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «uw» = vuw ∧
        σ.v64 «th» = vth ∧
        σ.v64 «cy» = (Arith.Mont.loop (redStep J.M vuw) 1 (J.N - 1) (T, c0)).2 ∧
        J.Mem G (Arith.Mont.loop (redStep J.M vuw) 1 (J.N - 1) (T, c0)).1 σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ σ.v32 «i» = vi ∧
      σ.v64 «uw» = vuw ∧ σ.v64 «th» = vth ∧ σ.v32 «j3» = BitVec.ofNat 32 (j + 1) ∧
      σ.v64 «cy» = (Arith.Mont.loop (redStep J.M vuw) 1 j (T, c0)).2 ∧
      J.Mem G (Arith.Mont.loop (redStep J.M vuw) 1 j (T, c0)).1 σ.mem) 1 (J.N - 1) ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hi, huw, hth, hc, hm⟩
    mrstep [hV, hV.fixed.hone, hi, huw, hth, hc, hm]
    rfl
  · intro j σ hj ⟨hV, hi, huw, hth, hjv, hc, hm⟩
    mrstep [hV.fixed.hn, hjv, ok.toNat_ofNat (by omega : j + 1 ≤ J.N)]
    exact ⟨by omega, show J.N = 1 + (J.N - 1) by omega⟩
  · intro j hj
    have hj1 : j + 1 < J.N := by omega
    refine Triple.block ?_
    intro σ ⟨hV, hi, huw, hth, hjv, hc, hm⟩
    mrstep [redBody, hV, hV.fixed.hmo, hV.fixed.hto, hi, huw, hth, hjv, hc, hm.readM ok hj1,
      hm.acc (j + 1) (Nat.le_of_lt hj1), ok.inbM hj1, rdM hj1, ok.inbT (Nat.le_of_lt hj1),
      rdT (Nat.le_of_lt hj1), add_ofNat_sub_one J.sT (Nat.le_add_left 1 j), Nat.add_sub_cancel,
      ok.inbT (by omega : j ≤ J.N), wrT (by omega : j ≤ J.N), Nat.add_comm 1 j, redStep]
    exact hm.storeT ok (by omega) _
  · intro σ ⟨hV, hi, huw, hth, hjv, hc, hm⟩
    exact ⟨hV, hi, huw, hth, hc, hm⟩

/-- Lines 137-194, the body of the outer loop. -/
def outerBody : Stmt :=
  .bin .w32 «ix» .add (.var «pb») (.var «i») ;;
  .load «w» «s» (.var «ix») ;;
  .widen «bw» (.var «w») ;;
  .assign .w64 «cy» (.lit 0) ;;
  .loop «j2» (.var «zero») (.var «n») macBody ;;
  .load «w» «s» (.var «tn») ;;
  .widen «t» (.var «w») ;;
  .bin .w64 «t» .add (.var «t») (.var «cy») ;;
  .narrow «w» (.var «t») ;;
  .store «s» (.var «tn») (.var «w») ;;
  .shift .w64 «th» .shr (.var «t») 32 ;;
  .load «w» «s» (.var «to») ;;
  .bin .w32 «u» .mul (.var «w») (.var «mp») ;;
  .widen «uw» (.var «u») ;;
  .widen «t» (.var «w») ;;
  .load «w» «c» (.var «mo») ;;
  .widen «pr» (.var «w») ;;
  .bin .w64 «pr» .mul (.var «pr») (.var «uw») ;;
  .bin .w64 «pr» .add (.var «pr») (.var «t») ;;
  .shift .w64 «cy» .shr (.var «pr») 32 ;;
  .loop «j3» (.var «one») (.var «n») redBody ;;
  .load «w» «s» (.var «tn») ;;
  .widen «t» (.var «w») ;;
  .bin .w64 «t» .add (.var «t») (.var «cy») ;;
  .narrow «w» (.var «t») ;;
  .bin .w32 «ix» .sub (.var «tn») (.lit 1) ;;
  .store «s» (.var «ix») (.var «w») ;;
  .shift .w64 «cy» .shr (.var «t») 32 ;;
  .bin .w64 «th» .add (.var «th») (.var «cy») ;;
  .narrow «w» (.var «th») ;;
  .store «s» (.var «tn») (.var «w»)

/-- One iteration of the outer loop is `outerStep` on the accumulator. -/
theorem outer_step {j : Nat} (hj : j < J.N) (T : Limbs) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ σ.v32 «i» = BitVec.ofNat 32 j ∧ J.Mem G T σ.mem)
      outerBody
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ σ.v32 «i» = BitVec.ofNat 32 j ∧
        J.Mem G (outerStep (G q.pa) (G q.pb) J.M J.cmp J.N j T) σ.mem) := by
  have hN : 1 ≤ J.N := by omega
  refine Triple.peel 4 ?_ (Triple.seq
    (mac_loop ok vo vops vbend vbm1 q G T ((G q.pb j).setWidth 64) (BitVec.ofNat 32 j)) ?_)
  · intro σ ⟨hV, hi, hm⟩
    mrstep [outerBody, hV, hV.hpb, hi, hm, hm.slot q.pb j hj, ok.inbG q.pb hj, rdG q.pb hj]
  refine Triple.peel 15 ?_ (Triple.seq
    (red_loop ok vo vops vbend vbm1 q G hN (macPhase (G q.pa) ((G q.pb j).setWidth 64) J.N T).1
      (((macPhase (G q.pa) ((G q.pb j).setWidth 64) J.N T).1 0 * J.cmp).setWidth 64)
      (macPhase (G q.pa) ((G q.pb j).setWidth 64) J.N T).2
      (((J.M 0).setWidth 64 *
          ((macPhase (G q.pa) ((G q.pb j).setWidth 64) J.N T).1 0 * J.cmp).setWidth 64 +
        ((macPhase (G q.pa) ((G q.pb j).setWidth 64) J.N T).1 0).setWidth 64) >>> (32 : Nat))
      (BitVec.ofNat 32 j)) ?_)
  · intro σ ⟨hV, hi, hbw, hc, hm⟩
    have hm1 := fun v => hm.storeT ok (Nat.le_refl J.N) v
    mrstep [hV, hV.fixed.htn, hV.fixed.hto, hV.fixed.hmo, hV.fixed.hmp, hi, hc,
      hm.acc J.N (Nat.le_refl _), ok.inbT (Nat.le_refl J.N), rdT (Nat.le_refl J.N),
      wrT (Nat.le_refl J.N), fun v => (hm1 v).readT0, fun v => (hm1 v).readM0 ok hN, ok.inbT0,
      rdT0, ok.inbM0 hN, rdM0 hN, macPhase]
    exact hm1 _
  · refine Triple.block ?_
    intro σ ⟨hV, hi, huw, hth, hc, hm⟩
    have hm1 := fun v => hm.storeT ok (Nat.sub_le J.N 1) v
    have hm2 := fun v v' => (hm1 v).storeT ok (Nat.le_refl J.N) v'
    mrstep [hV, hV.fixed.htn, hi, hth, hc, hm.acc J.N (Nat.le_refl _),
      ok.inbT (Nat.le_refl J.N), rdT (Nat.le_refl J.N), wrT (Nat.le_refl J.N),
      add_ofNat_sub_one J.sT hN, ok.inbT (Nat.sub_le J.N 1), wrT (Nat.sub_le J.N 1),
      outerStep, redPhase]
    exact hm2 _ _

/-- The outer loop iterates `outerStep` over the limbs of the second operand. -/
theorem outer_loop (T : Limbs) :
    Triple J.env J.Rd J.Wr (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ J.Mem G T σ.mem)
      (.loop «i» (.var «zero») (.var «n») outerBody)
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
        J.Mem G (Arith.Mont.loop (outerStep (G q.pa) (G q.pb) J.M J.cmp J.N) 0 J.N T) σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
      σ.v32 «i» = BitVec.ofNat 32 j ∧
      J.Mem G (Arith.Mont.loop (outerStep (G q.pa) (G q.pb) J.M J.cmp J.N) 0 j T) σ.mem)
      0 J.N ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hm⟩
    mrstep [hV, hV.fixed.hzero, hm]
    rfl
  · intro j σ hj ⟨hV, hi, hm⟩
    mrstep [hV.fixed.hn, hi, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine (outer_step ok vo vops vbend vbm1 q G hj _).post ?_
    intro σ ⟨hV, hi, hm⟩
    mrstep [hV, hi, hm]
  · intro σ ⟨hV, hi, hm⟩
    exact ⟨hV, hm⟩

/-- `for j1 := to; j1 < te; j1++ { s[j1] = 0 }` clears the accumulator. -/
theorem zero_loop (T : Limbs) :
    Triple J.env J.Rd J.Wr (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ J.Mem G T σ.mem)
      (.loop «j1» (.var «to») (.var «te») (.store «s» (.var «j1») (.lit 0)))
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
        J.Mem G (Arith.Mont.loop (fun j t => upd t j 0) 0 (J.N + 1) T) σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
      σ.v32 «j1» = J.sT + BitVec.ofNat 32 j ∧
      J.Mem G (Arith.Mont.loop (fun j t => upd t j 0) 0 j T) σ.mem) J.sT.toNat (J.N + 1)
      ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hm⟩
    mrstep [hV, hV.fixed.hto, hm, add_ofNat_zero]
  · intro j σ hj ⟨hV, hjv, hm⟩
    mrstep [hV.fixed.hte, hjv, ok.sT_add hj, ok.sT_add (Nat.le_refl _)]
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hV, hjv, hm⟩
    mrstep [hV, hjv, ok.inbT (Nat.le_of_lt_succ hj), wrT (Nat.le_of_lt_succ hj), add_ofNat_succ]
    exact hm.storeT ok (Nat.le_of_lt_succ hj) _
  · intro σ ⟨hV, hjv, hm⟩
    exact ⟨hV, hm⟩

/-- Lines 198-209, the body of the trial subtraction. -/
def subBody : Stmt :=
  .bin .w32 «ix» .add (.var «to») (.var «j4») ;;
  .load «w» «s» (.var «ix») ;;
  .widen «t» (.var «w») ;;
  .bin .w32 «ix» .add (.var «mo») (.var «j4») ;;
  .load «w» «c» (.var «ix») ;;
  .widen «pr» (.var «w») ;;
  .bin .w64 «t» .sub (.var «t») (.var «pr») ;;
  .bin .w64 «t» .sub (.var «t») (.var «br») ;;
  .shift .w64 «br» .shr (.var «t») 63 ;;
  .narrow «w» (.var «t») ;;
  .bin .w32 «ix» .add (.var «pd») (.var «j4») ;;
  .store «s» (.var «ix») (.var «w»)

/-- The trial subtraction writes `T - m` to the destination slot. -/
theorem sub_loop (T D : Limbs) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ σ.v64 «br» = 0 ∧ J.Mem (put G q.pd D) T σ.mem)
      (.loop «j4» (.var «zero») (.var «n») subBody)
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
        σ.v64 «br» = (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).2 ∧
        J.Mem (put G q.pd (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).1) T σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
      σ.v32 «j4» = BitVec.ofNat 32 j ∧
      σ.v64 «br» = (Arith.Mont.loop (subStep T J.M) 0 j (D, 0)).2 ∧
      J.Mem (put G q.pd (Arith.Mont.loop (subStep T J.M) 0 j (D, 0)).1) T σ.mem) 0 J.N
      ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hbr, hm⟩
    mrstep [hV, hV.fixed.hzero, hbr, hm]
    rfl
  · intro j σ hj ⟨hV, hjv, hbr, hm⟩
    mrstep [hV.fixed.hn, hjv, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hV, hjv, hbr, hm⟩
    mrstep [subBody, hV, hV.fixed.hto, hV.fixed.hmo, hV.hpd, hjv, hbr,
      hm.acc j (Nat.le_of_lt hj), hm.readM ok hj, ok.inbT (Nat.le_of_lt hj),
      rdT (Nat.le_of_lt hj), ok.inbM hj, rdM hj, ok.inbG q.pd hj, wrG q.pd hj, subStep]
    exact hm.storeD ok hj _
  · intro σ ⟨hV, hjv, hbr, hm⟩
    exact ⟨hV, hbr, hm⟩

/-- Lines 215-218, the body of the copy-back loop. -/
def copyBody : Stmt :=
  .bin .w32 «ix» .add (.var «to») (.var «j5») ;;
  .load «w» «s» (.var «ix») ;;
  .bin .w32 «ix» .add (.var «pd») (.var «j5») ;;
  .store «s» (.var «ix») (.var «w»)

/-- The copy-back loop writes the accumulator to the destination slot. -/
theorem copy_loop (T D : Limbs) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ J.Mem (put G q.pd D) T σ.mem)
      (.loop «j5» (.var «zero») (.var «n») copyBody)
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
        J.Mem (put G q.pd (Arith.Mont.loop (fun j d => upd d j (T j)) 0 J.N D)) T σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
      σ.v32 «j5» = BitVec.ofNat 32 j ∧
      J.Mem (put G q.pd (Arith.Mont.loop (fun j d => upd d j (T j)) 0 j D)) T σ.mem) 0 J.N
      ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hm⟩
    mrstep [hV, hV.fixed.hzero, hm]
    rfl
  · intro j σ hj ⟨hV, hjv, hm⟩
    mrstep [hV.fixed.hn, hjv, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hV, hjv, hm⟩
    mrstep [copyBody, hV, hV.fixed.hto, hV.hpd, hjv, hm.acc j (Nat.le_of_lt hj),
      ok.inbT (Nat.le_of_lt hj), rdT (Nat.le_of_lt hj), ok.inbG q.pd hj, wrG q.pd hj]
    exact hm.storeD ok hj _
  · intro σ ⟨hV, hjv, hm⟩
    exact ⟨hV, hm⟩

/-- Lines 196-220: trial subtraction and conditional copy-back. -/
def finishCode : Stmt :=
  .assign .w64 «br» (.lit 0) ;;
  .loop «j4» (.var «zero») (.var «n») subBody ;;
  .load «w» «s» (.var «tn») ;;
  .narrow «u» (.var «br») ;;
  .ifThen .w32 .lt (.var «w») (.var «u») (.loop «j5» (.var «zero») (.var «n») copyBody)

/-- The conditional subtraction is `finish` on the destination slot. -/
theorem finish_triple (T D : Limbs) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ J.Mem (put G q.pd D) T σ.mem) finishCode
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
        J.Mem (put G q.pd (finish T J.M J.N D)) T σ.mem) := by
  refine Triple.peel 1 ?_ (Triple.seq (sub_loop ok vo vops vbend vbm1 q G T D) ?_)
  · intro σ ⟨hV, hm⟩
    mrstep [finishCode, hV, hm]
  refine Triple.peel 2 (M := fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ σ.v32 «w» = T J.N ∧
    σ.v32 «u» = (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).2.setWidth 32 ∧
    J.Mem (put G q.pd (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).1) T σ.mem) ?_ ?_
  · intro σ ⟨hV, hbr, hm⟩
    mrstep [hV, hV.fixed.htn, hbr, hm, hm.acc J.N (Nat.le_refl _), ok.inbT (Nat.le_refl J.N),
      rdT (Nat.le_refl J.N)]
  by_cases hlt : T J.N < (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).2.setWidth 32
  · have e : finish T J.M J.N D = Arith.Mont.loop (fun j d => upd d j (T j)) 0 J.N
        (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).1 := ite_eq_left hlt
    rw [e]
    refine Triple.ifThen
      (.pre (fun σ h => ⟨h.1.1, h.1.2.2.2⟩) (copy_loop ok vo vops vbend vbm1 q G T _)) ?_
    intro σ ⟨hV, hw, hu, hm⟩ hc
    simp only [Opd.eval_var32, hw, hu, cmp_lt_false] at hc
    exact absurd hlt hc
  · have e : finish T J.M J.N D = (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).1 :=
      ite_eq_right hlt
    rw [e]
    refine Triple.ifThen ?_ (fun σ h _ => ⟨h.1, h.2.2.2⟩)
    intro σ ⟨⟨hV, hw, hu, hm⟩, hc⟩
    simp only [Opd.eval_var32, hw, hu, cmp_lt_true] at hc
    exact absurd hc hlt

/-- Lines 133-220: one multiplication. -/
def mulCode : Stmt :=
  .loop «j1» (.var «to») (.var «te») (.store «s» (.var «j1») (.lit 0)) ;;
  .loop «i» (.var «zero») (.var «n») outerBody ;;
  finishCode

/-- One multiplication is the kernel's multiply step `J.mm` on the selected
    slots: it replaces the accumulator and slot `q.pd`. -/
theorem mul_triple (T : Limbs) :
    Triple J.env J.Rd J.Wr (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧ J.Mem G T σ.mem) mulCode
      (fun σ => J.Vars vo vops vbend vbm1 q σ.v32 ∧
        J.Mem (put G q.pd (J.mm (G q.pa) (G q.pb) T (G q.pd)).2)
          (J.mm (G q.pa) (G q.pb) T (G q.pd)).1 σ.mem) :=
  Triple.seq (zero_loop ok vo vops vbend vbm1 q G T)
    (Triple.seq (outer_loop ok vo vops vbend vbm1 q G _)
      (.pre (fun σ h => by rw [put_self]; exact h)
        (finish_triple ok vo vops vbend vbm1 q G _ (G q.pd))))

end Mul

end Job

end Kern.MillerRabin
