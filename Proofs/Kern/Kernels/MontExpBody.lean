import Proofs.Kern.Kernels.MontMulMem
import Proofs.Kern.Ast.MontExp
import Proofs.Arith.Mont.MontExp

/-! The body of `MontExp` against the arithmetic model, for one thread.

`body_triple` at the end of this file: the syntax tree the compiler
compiles (`Ast.MontExp.body`), run by one thread from the memory of a
launch, stays in bounds and inside the contract's footprint, and leaves in
its output slot exactly what `Arith.Mont.montExp` computes, with the
kernel's own multiply step `montMulCore`, from the limbs of its record.
Only layout facts are assumed (`Job.Ok`).

Memory is described by `Job.Mem G T Z μ`: `μ` is the initial memory except
that the four scratch slots are the limb vectors `G`, the accumulator is
`T` and the output slot is `Z`. The proof follows the kernel:

* the multiplication (`mul_triple`) is `montMulCore` on the selected
  slots, as in `MontMulBody.lean` but with operands and destination in the
  scratch, where the destination may be an operand;
* the selection of operands and the exponent scanner are executed path by
  path and agree with `expSel`; one iteration of the main loop is
  `expStep` (`step_triple`), and the scanner invariant of the model
  (`Ok.scan`) keeps the exponent loads in bounds;
* the set-up loop is `expInitStep`, and the copy-out loop writes slot `A`.

Line numbers refer to `src/math/big/_gen/kernels/montexp.go`. -/
namespace Kern.MontExp
open Arith.Mont (Limbs upd macStep macPhase redStep redPhase outerStep subStep finish montMulCore
  Slot Slots Scan Sel MulFn mulStep scanStep ScanInv expSel expStep expInitStep ExpSt montExp)
open Kern.Mont Ast.MontExp

/-- What one working thread of a launch sees: the buffers, the memory at
    the start of the launch, its `tx`, and the parameters `n` and `e`. -/
structure Job where
  env : BufEnv
  mem : Memory
  cx : U32
  cn : U32
  ce : U32

/-- Slots `G` with slot `p` replaced by `v`. -/
def put (G : Slot → Limbs) (p : Slot) (v : Limbs) : Slot → Limbs :=
  fun q => if q = p then v else G q

theorem put_same (G : Slot → Limbs) (p : Slot) (v : Limbs) : put G p v p = v := ite_eq_left rfl

theorem put_put (G : Slot → Limbs) (p : Slot) (v v' : Limbs) :
    put (put G p v) p v' = put G p v' := by
  funext q; unfold put; split <;> rfl

theorem put_self (G : Slot → Limbs) (p : Slot) : put G p (G p) = G := by
  funext q; unfold put; split
  · rename_i h; rw [h]
  · rfl

namespace Job
variable (J : Job)

/-- Limbs per number and per exponent. -/
def N : Nat := J.cn.toNat
def E : Nat := J.ce.toNat

/-- Words per record of `c` and per thread's scratch in `s`. -/
def RL : Nat := 3 * J.N + J.E + 1
def SL : Nat := 5 * J.N + 1

/-- The offsets the kernel computes: of the record's modulus, `R² mod m`,
    base and exponent in `c`; of the thread's scratch in `s`, its four
    slots and its accumulator; and of the output slot in `z`. -/
def rm : U32 := J.cx * (J.cn * 3 + J.ce + 1)
def rr : U32 := J.rm + J.cn
def rx : U32 := J.rr + J.cn
def ry : U32 := J.rx + J.cn
def sx : U32 := J.cx * (J.cn * 5 + 1)
def off : Slot → U32
  | .X => J.sx
  | .Y => J.sx + J.cn
  | .Z => J.sx + J.cn + J.cn
  | .A => J.sx + J.cn + J.cn + J.cn
def st : U32 := J.sx + J.cn + J.cn + J.cn + J.cn
def oz : U32 := J.cx * J.cn

/-- The record's `mp`. -/
def cmp : U32 := J.mem (J.env.addr «c» (J.ry + J.ce))

/-- Position of a slot in the thread's scratch. -/
def pos : Slot → Nat
  | .X => 0
  | .Y => J.N
  | .Z => J.N + J.N
  | .A => J.N + J.N + J.N

/-- The record: modulus, `R² mod m`, base and exponent. -/
def M : Limbs := limbs J.env J.mem «c» J.rm
def RR : Limbs := limbs J.env J.mem «c» J.rr
def X : Limbs := limbs J.env J.mem «c» J.rx
def Y : Limbs := limbs J.env J.mem «c» J.ry

/-- The scratch slots, the accumulator and the output slot as found. -/
def G0 (p : Slot) : Limbs := limbs J.env J.mem «s» (J.off p)
def T0 : Limbs := limbs J.env J.mem «s» J.st
def Z0 : Limbs := limbs J.env J.mem «z» J.oz
def sl0 : Slots := ⟨J.G0 .X, J.G0 .Y, J.G0 .Z, J.G0 .A, J.T0⟩

/-- The kernel's multiply step for this record. -/
def mm : MulFn := fun a b t d => montMulCore a b J.M J.cmp J.N t d

/-- Cells the thread loads: its record and its scratch. -/
def Rd (x : Addr) : Prop := InSpan J.env «c» J.rm J.RL x ∨ InSpan J.env «s» J.sx J.SL x

/-- Cells the thread stores: its scratch and its output slot. -/
def Wr (x : Addr) : Prop := InSpan J.env «s» J.sx J.SL x ∨ InSpan J.env «z» J.oz J.N x

/-- The contract of a working thread. -/
structure Ok : Prop where
  valid : J.env.Valid 3
  /-- at least one limb -/
  n1 : 1 ≤ J.N
  /-- the record lies in `c`, the scratch in `s`, the output slot in `z` -/
  lenC : (J.cx.toNat + 1) * J.RL ≤ J.env.len «c»
  lenS : (J.cx.toNat + 1) * J.SL ≤ J.env.len «s»
  lenZ : (J.cx.toNat + 1) * J.N ≤ J.env.len «z»
  /-- indices fit in a u32 -/
  c32 : J.env.len «c» < 2^32
  s32 : J.env.len «s» < 2^32
  z32 : J.env.len «z» ≤ 2^32
  /-- the operation count `64e+3` does not wrap -/
  ops32 : 64 * J.E + 3 < 2^32
  /-- the buffers do not overlap -/
  apartCS : Apart J.env «c» «s»
  apartCZ : Apart J.env «c» «z»
  apartSZ : Apart J.env «s» «z»

variable {J}

/-! ### Offsets -/

theorem ofNat_N : BitVec.ofNat 32 J.N = J.cn := ofNat_toNat _
theorem ofNat_E : BitVec.ofNat 32 J.E = J.ce := ofNat_toNat _

/-- `o + n + j` as an index from `o`. -/
theorem add_cn (o : U32) (j : Nat) :
    o + J.cn + BitVec.ofNat 32 j = o + BitVec.ofNat 32 (J.N + j) := by
  rw [BitVec.ofNat_add, ofNat_N, BitVec.add_assoc]

theorem off_eq (p : Slot) (j : Nat) :
    J.off p + BitVec.ofNat 32 j = J.sx + BitVec.ofNat 32 (J.pos p + j) := by
  cases p
  · show J.sx + _ = J.sx + BitVec.ofNat 32 (0 + j); rw [Nat.zero_add]
  · exact add_cn _ _
  · show J.sx + J.cn + J.cn + _ = J.sx + BitVec.ofNat 32 (J.N + J.N + j)
    rw [add_cn, add_cn, Nat.add_assoc]
  · show J.sx + J.cn + J.cn + J.cn + _ = J.sx + BitVec.ofNat 32 (J.N + J.N + J.N + j)
    simp only [add_cn, Nat.add_assoc]

theorem st_eq (j : Nat) :
    J.st + BitVec.ofNat 32 j = J.sx + BitVec.ofNat 32 (J.N + J.N + J.N + J.N + j) := by
  show J.sx + J.cn + J.cn + J.cn + J.cn + _ = _
  simp only [add_cn, Nat.add_assoc]

theorem rr_eq (j : Nat) : J.rr + BitVec.ofNat 32 j = J.rm + BitVec.ofNat 32 (J.N + j) :=
  add_cn _ _

theorem rx_eq (j : Nat) : J.rx + BitVec.ofNat 32 j = J.rm + BitVec.ofNat 32 (J.N + J.N + j) := by
  show J.rm + J.cn + J.cn + _ = _
  rw [add_cn, add_cn, Nat.add_assoc]

theorem ry_eq (j : Nat) :
    J.ry + BitVec.ofNat 32 j = J.rm + BitVec.ofNat 32 (J.N + J.N + J.N + j) := by
  show J.rm + J.cn + J.cn + J.cn + _ = _
  simp only [add_cn, Nat.add_assoc]

theorem pos_lt (p : Slot) {j : Nat} (hj : j < J.N) : J.pos p + j < J.SL := by
  cases p <;> simp only [pos, SL] <;> omega

theorem acc_lt {j : Nat} (hj : j ≤ J.N) : J.N + J.N + J.N + J.N + j < J.SL := by
  simp only [SL]; omega

/-- Different slot elements have different positions. -/
theorem pos_inj {p q : Slot} {j k : Nat} (hj : j < J.N) (hk : k < J.N)
    (h : J.pos p + j = J.pos q + k) : p = q ∧ j = k := by
  cases p <;> cases q <;> simp only [pos] at h <;> first | exact ⟨rfl, by omega⟩ | omega

theorem pos_ne_acc (p : Slot) {j k : Nat} (hj : j < J.N) :
    J.pos p + j ≠ J.N + J.N + J.N + J.N + k := by
  cases p <;> simp only [pos] <;> omega

/-! ### Spans -/

private theorem three : (3 : U32).toNat = 3 := rfl
private theorem five : (5 : U32).toNat = 5 := rfl
private theorem one' : (1 : U32).toNat = 1 := rfl

theorem Ok.rm_toNat (ok : J.Ok) : J.rm.toNat = J.cx.toNat * J.RL := by
  have h := ok.lenC
  have h32 := ok.c32
  rw [Nat.succ_mul] at h
  have hRL : J.RL = 3 * J.N + J.E + 1 := rfl
  have e1 : (J.cn * 3).toNat = J.N * 3 :=
    (toNat_mul_lt (by rw [three]; show J.N * 3 < _; omega)).trans (by rw [three]; rfl)
  have e2 : (J.cn * 3 + J.ce).toNat = J.N * 3 + J.E :=
    (toNat_add_lt (by rw [e1]; show _ + J.E < _; omega)).trans (by rw [e1]; rfl)
  have e3 : (J.cn * 3 + J.ce + 1).toNat = J.RL :=
    (toNat_add_lt (by rw [e2, one']; omega)).trans (by rw [e2, one']; omega)
  exact (toNat_mul_lt (by rw [e3]; omega)).trans (by rw [e3])

theorem Ok.spanC (ok : J.Ok) : Span J.env «c» J.rm J.RL := by
  have h := ok.lenC
  have h32 := ok.c32
  rw [Nat.succ_mul] at h
  exact ⟨by rw [ok.rm_toNat]; exact h, by rw [ok.rm_toNat]; omega⟩

theorem Ok.sx_toNat (ok : J.Ok) : J.sx.toNat = J.cx.toNat * J.SL := by
  have h := ok.lenS
  have h32 := ok.s32
  rw [Nat.succ_mul] at h
  have hSL : J.SL = 5 * J.N + 1 := rfl
  have e1 : (J.cn * 5).toNat = J.N * 5 :=
    (toNat_mul_lt (by rw [five]; show J.N * 5 < _; omega)).trans (by rw [five]; rfl)
  have e2 : (J.cn * 5 + 1).toNat = J.SL :=
    (toNat_add_lt (by rw [e1, one']; omega)).trans (by rw [e1, one']; omega)
  exact (toNat_mul_lt (by rw [e2]; omega)).trans (by rw [e2])

/-- The scratch, with room for the end index `te`. -/
theorem Ok.sx_end (ok : J.Ok) : J.sx.toNat + J.SL < 2^32 := by
  have h := ok.lenS
  have h32 := ok.s32
  rw [Nat.succ_mul] at h
  rw [ok.sx_toNat]; omega

theorem Ok.spanS (ok : J.Ok) : Span J.env «s» J.sx J.SL := by
  have h := ok.lenS
  have := ok.sx_end
  rw [Nat.succ_mul] at h
  exact ⟨by rw [ok.sx_toNat]; exact h, by omega⟩

theorem Ok.oz_toNat (ok : J.Ok) : J.oz.toNat = J.cx.toNat * J.N := by
  have h := ok.lenZ
  have h32 := ok.z32
  rw [Nat.succ_mul] at h
  rcases Nat.eq_zero_or_pos J.N with h0 | h0
  · show (J.cx * J.cn).toNat = _
    rw [BitVec.toNat_mul]; show _ * J.N % _ = _; rw [h0]; rfl
  · exact toNat_mul_lt (by show _ * J.N < _; omega)

theorem Ok.spanZ (ok : J.Ok) : Span J.env «z» J.oz J.N := by
  have h := ok.lenZ
  have h32 := ok.z32
  rw [Nat.succ_mul] at h
  exact ⟨by rw [ok.oz_toNat]; exact h, by rw [ok.oz_toNat]; omega⟩

/-- `n` is a u32 with room to spare. -/
theorem Ok.n32 (ok : J.Ok) : J.N + 1 < 2^32 := by
  have := ok.sx_end
  have hSL : J.SL = 5 * J.N + 1 := rfl
  omega

/-- A loop counter up to `n` is its own u32. -/
theorem Ok.toNat_ofNat (ok : J.Ok) {j : Nat} (hj : j ≤ J.N) : (BitVec.ofNat 32 j).toNat = j := by
  have := ok.n32
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- The accumulator indices up to and including the end `te` do not wrap. -/
theorem Ok.st_add (ok : J.Ok) {k : Nat} (hk : k ≤ J.N + 1) :
    (J.st + BitVec.ofNat 32 k).toNat = J.st.toNat + k := by
  have h := ok.sx_end
  have hSL : J.SL = 5 * J.N + 1 := rfl
  have key : ∀ i, i ≤ J.SL → (J.sx + BitVec.ofNat 32 i).toNat = J.sx.toNat + i := by
    intro i hi
    have e : (BitVec.ofNat 32 i).toNat = i := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact (toNat_add_lt (by rw [e]; omega)).trans (by rw [e])
  have e0 := key (J.N + J.N + J.N + J.N + 0) (by omega)
  rw [← st_eq, add_ofNat_zero] at e0
  rw [st_eq, key _ (by omega), e0]; omega

/-! ### Footprint membership and bounds -/

theorem Ok.inbG (ok : J.Ok) (p : Slot) {j : Nat} (hj : j < J.N) :
    (J.off p + BitVec.ofNat 32 j).toNat < J.env.len «s» := by
  rw [off_eq]; exact ok.spanS.inb (pos_lt p hj)
theorem rdG (p : Slot) {j : Nat} (hj : j < J.N) :
    J.Rd (J.env.addr «s» (J.off p + BitVec.ofNat 32 j)) :=
  .inr ⟨_, pos_lt p hj, by rw [off_eq]⟩
theorem wrG (p : Slot) {j : Nat} (hj : j < J.N) :
    J.Wr (J.env.addr «s» (J.off p + BitVec.ofNat 32 j)) :=
  .inl ⟨_, pos_lt p hj, by rw [off_eq]⟩

theorem Ok.inbT (ok : J.Ok) {j : Nat} (hj : j ≤ J.N) :
    (J.st + BitVec.ofNat 32 j).toNat < J.env.len «s» := by
  rw [st_eq]; exact ok.spanS.inb (acc_lt hj)
theorem rdT {j : Nat} (hj : j ≤ J.N) : J.Rd (J.env.addr «s» (J.st + BitVec.ofNat 32 j)) :=
  .inr ⟨_, acc_lt hj, by rw [st_eq]⟩
theorem wrT {j : Nat} (hj : j ≤ J.N) : J.Wr (J.env.addr «s» (J.st + BitVec.ofNat 32 j)) :=
  .inl ⟨_, acc_lt hj, by rw [st_eq]⟩

theorem Ok.inbT0 (ok : J.Ok) : J.st.toNat < J.env.len «s» := by
  have := ok.inbT (Nat.zero_le J.N)
  rwa [add_ofNat_zero] at this
theorem rdT0 : J.Rd (J.env.addr «s» J.st) := by
  have := rdT (J := J) (Nat.zero_le J.N)
  rwa [add_ofNat_zero] at this

theorem Ok.inbZ (ok : J.Ok) {j : Nat} (hj : j < J.N) :
    (J.oz + BitVec.ofNat 32 j).toNat < J.env.len «z» := ok.spanZ.inb hj
theorem wrZ {j : Nat} (hj : j < J.N) : J.Wr (J.env.addr «z» (J.oz + BitVec.ofNat 32 j)) :=
  .inr ⟨j, hj, rfl⟩

private theorem m_lt {j : Nat} (hj : j < J.N) : j < J.RL := by simp only [RL]; omega
private theorem rr_lt {j : Nat} (hj : j < J.N) : J.N + j < J.RL := by simp only [RL]; omega
private theorem rx_lt {j : Nat} (hj : j < J.N) : J.N + J.N + j < J.RL := by simp only [RL]; omega
private theorem ry_lt {j : Nat} (hj : j ≤ J.E) : J.N + J.N + J.N + j < J.RL := by
  simp only [RL]; omega

theorem Ok.inbM (ok : J.Ok) {j : Nat} (hj : j < J.N) :
    (J.rm + BitVec.ofNat 32 j).toNat < J.env.len «c» := ok.spanC.inb (m_lt hj)
theorem rdM {j : Nat} (hj : j < J.N) : J.Rd (J.env.addr «c» (J.rm + BitVec.ofNat 32 j)) :=
  .inl ⟨j, m_lt hj, rfl⟩

theorem Ok.inbM0 (ok : J.Ok) (hN : 0 < J.N) : J.rm.toNat < J.env.len «c» := by
  have := ok.inbM hN
  rwa [add_ofNat_zero] at this
theorem rdM0 (hN : 0 < J.N) : J.Rd (J.env.addr «c» J.rm) := by
  have := rdM (J := J) hN
  rwa [add_ofNat_zero] at this

theorem Ok.inbRR (ok : J.Ok) {j : Nat} (hj : j < J.N) :
    (J.rr + BitVec.ofNat 32 j).toNat < J.env.len «c» := by
  rw [rr_eq]; exact ok.spanC.inb (rr_lt hj)
theorem rdRR {j : Nat} (hj : j < J.N) : J.Rd (J.env.addr «c» (J.rr + BitVec.ofNat 32 j)) :=
  .inl ⟨_, rr_lt hj, by rw [rr_eq]⟩

theorem Ok.inbX (ok : J.Ok) {j : Nat} (hj : j < J.N) :
    (J.rx + BitVec.ofNat 32 j).toNat < J.env.len «c» := by
  rw [rx_eq]; exact ok.spanC.inb (rx_lt hj)
theorem rdX {j : Nat} (hj : j < J.N) : J.Rd (J.env.addr «c» (J.rx + BitVec.ofNat 32 j)) :=
  .inl ⟨_, rx_lt hj, by rw [rx_eq]⟩

/-- Exponent limb `j`; `j = e` is the record's `mp`. -/
theorem Ok.inbY (ok : J.Ok) {j : Nat} (hj : j ≤ J.E) :
    (J.ry + BitVec.ofNat 32 j).toNat < J.env.len «c» := by
  rw [ry_eq]; exact ok.spanC.inb (ry_lt hj)
theorem rdY {j : Nat} (hj : j ≤ J.E) : J.Rd (J.env.addr «c» (J.ry + BitVec.ofNat 32 j)) :=
  .inl ⟨_, ry_lt hj, by rw [ry_eq]⟩

/-! ### Memory during the exponentiation -/

/-- The memory of a working thread: unchanged outside its write footprint,
    with scratch slots `G`, accumulator `T` and output slot `Z`. -/
structure Mem (J : Job) (G : Slot → Limbs) (T Z : Limbs) (μ : Memory) : Prop where
  frame : ∀ x, ¬ J.Wr x → μ x = J.mem x
  slot : ∀ p j, j < J.N → μ (J.env.addr «s» (J.off p + BitVec.ofNat 32 j)) = G p j
  acc : ∀ j, j ≤ J.N → μ (J.env.addr «s» (J.st + BitVec.ofNat 32 j)) = T j
  out : ∀ j, j < J.N → μ (J.env.addr «z» (J.oz + BitVec.ofNat 32 j)) = Z j

namespace Mem
variable {G : Slot → Limbs} {T Z : Limbs} {μ : Memory}

/-- The initial memory. -/
theorem init : J.Mem J.G0 J.T0 J.Z0 J.mem :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A word of the record still has its initial value. -/
theorem readC (ok : J.Ok) (h : J.Mem G T Z μ) {i : Nat} (hi : i < J.RL) :
    μ (J.env.addr «c» (J.rm + BitVec.ofNat 32 i)) =
      J.mem (J.env.addr «c» (J.rm + BitVec.ofNat 32 i)) := by
  refine h.frame _ ?_
  rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
  · exact ok.spanC.apart ok.apartCS hi (ok.spanS.inb hk) e
  · exact ok.spanC.apart ok.apartCZ hi (ok.spanZ.inb hk) e

theorem readM (ok : J.Ok) (h : J.Mem G T Z μ) {j : Nat} (hj : j < J.N) :
    μ (J.env.addr «c» (J.rm + BitVec.ofNat 32 j)) = J.M j := h.readC ok (m_lt hj)

theorem readM0 (ok : J.Ok) (h : J.Mem G T Z μ) (hN : 0 < J.N) :
    μ (J.env.addr «c» J.rm) = J.M 0 := by
  have := h.readM ok hN
  rwa [add_ofNat_zero] at this

theorem readRR (ok : J.Ok) (h : J.Mem G T Z μ) {j : Nat} (hj : j < J.N) :
    μ (J.env.addr «c» (J.rr + BitVec.ofNat 32 j)) = J.RR j := by
  show _ = J.mem (J.env.addr «c» (J.rr + BitVec.ofNat 32 j))
  rw [rr_eq]; exact h.readC ok (rr_lt hj)

theorem readX (ok : J.Ok) (h : J.Mem G T Z μ) {j : Nat} (hj : j < J.N) :
    μ (J.env.addr «c» (J.rx + BitVec.ofNat 32 j)) = J.X j := by
  show _ = J.mem (J.env.addr «c» (J.rx + BitVec.ofNat 32 j))
  rw [rx_eq]; exact h.readC ok (rx_lt hj)

theorem readY (ok : J.Ok) (h : J.Mem G T Z μ) {j : Nat} (hj : j ≤ J.E) :
    μ (J.env.addr «c» (J.ry + BitVec.ofNat 32 j)) = J.Y j := by
  show _ = J.mem (J.env.addr «c» (J.ry + BitVec.ofNat 32 j))
  rw [ry_eq]; exact h.readC ok (ry_lt hj)

theorem readT0 (h : J.Mem G T Z μ) : μ (J.env.addr «s» J.st) = T 0 := by
  have := h.acc 0 (Nat.zero_le _)
  rwa [add_ofNat_zero] at this

/-- A store to scratch word `i` of the thread, in terms of what it does
    to the slots and the accumulator. -/
private theorem store (ok : J.Ok) (h : J.Mem G T Z μ) {i : Nat} (hi : i < J.SL) (v : U32)
    {G' : Slot → Limbs} {T' : Limbs}
    (hG : ∀ p j, j < J.N → G' p j = if J.pos p + j = i then v else G p j)
    (hT : ∀ j, j ≤ J.N → T' j = if J.N + J.N + J.N + J.N + j = i then v else T j) :
    J.Mem G' T' Z (update μ (J.env.addr «s» (J.sx + BitVec.ofNat 32 i)) v) := by
  have hne : ∀ {k}, k < J.SL → k ≠ i → J.env.addr «s» (J.sx + BitVec.ofNat 32 k) ≠
      J.env.addr «s» (J.sx + BitVec.ofNat 32 i) :=
    fun hk hki e => hki (ok.spanS.inj ok.valid (by decide) hk hi e)
  refine ⟨fun x hx => ?_, fun p j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [update_other _ _ _ _ (fun e => hx (.inl ⟨i, hi, e⟩))]; exact h.frame x hx
  · rw [hG p j hj, off_eq]
    split
    · rename_i e; rw [e, update_same]
    · rename_i e; rw [update_other _ _ _ _ (hne (pos_lt p hj) e), ← off_eq]; exact h.slot p j hj
  · rw [hT j hj, st_eq]
    split
    · rename_i e; rw [e, update_same]
    · rename_i e; rw [update_other _ _ _ _ (hne (acc_lt hj) e), ← st_eq]; exact h.acc j hj
  · rw [update_other _ _ _ _ (fun e => ok.spanS.apart ok.apartSZ hi (ok.spanZ.inb hj) e.symm)]
    exact h.out j hj

/-- A store to accumulator word `j`. -/
theorem storeT (ok : J.Ok) (h : J.Mem G T Z μ) {j : Nat} (hj : j ≤ J.N) (v : U32) :
    J.Mem G (upd T j v) Z (update μ (J.env.addr «s» (J.st + BitVec.ofNat 32 j)) v) := by
  rw [st_eq]
  refine h.store ok (acc_lt hj) v (fun p k hk => ?_) (fun k hk => ?_)
  · rw [ite_eq_right (pos_ne_acc p hk)]
  · unfold upd
    by_cases e : k = j
    · rw [ite_eq_left e, ite_eq_left (by rw [e])]
    · rw [ite_eq_right e, ite_eq_right (by omega)]

/-- A store to limb `j` of slot `p`. -/
theorem storeG (ok : J.Ok) (h : J.Mem G T Z μ) (p : Slot) {j : Nat} (hj : j < J.N) (v : U32) :
    J.Mem (put G p (upd (G p) j v)) T Z
      (update μ (J.env.addr «s» (J.off p + BitVec.ofNat 32 j)) v) := by
  rw [off_eq]
  refine h.store ok (pos_lt p hj) v (fun q k hk => ?_) (fun k hk => ?_)
  · unfold put upd
    by_cases e : J.pos q + k = J.pos p + j
    · obtain ⟨rfl, rfl⟩ := pos_inj hk hj e
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e]
      by_cases e' : q = p
      · subst e'
        rw [ite_eq_left rfl, ite_eq_right (fun e'' => e (by rw [e'']))]
      · rw [ite_eq_right e']
  · rw [ite_eq_right (fun e => pos_ne_acc p hj e.symm)]

/-- A store to limb `j` of a slot whose contents are being replaced. -/
theorem storeD (ok : J.Ok) {p : Slot} {D : Limbs} (h : J.Mem (put G p D) T Z μ) {j : Nat}
    (hj : j < J.N) (v : U32) :
    J.Mem (put G p (upd D j v)) T Z
      (update μ (J.env.addr «s» (J.off p + BitVec.ofNat 32 j)) v) := by
  have := h.storeG ok p hj v
  rwa [put_put, put_same] at this

/-- A store to limb `j` of the output slot. -/
theorem storeZ (ok : J.Ok) (h : J.Mem G T Z μ) {j : Nat} (hj : j < J.N) (v : U32) :
    J.Mem G T (upd Z j v) (update μ (J.env.addr «z» (J.oz + BitVec.ofNat 32 j)) v) := by
  have hs : ∀ {i}, i < J.SL → J.env.addr «s» (J.sx + BitVec.ofNat 32 i) ≠
      J.env.addr «z» (J.oz + BitVec.ofNat 32 j) :=
    fun hi => ok.spanS.apart ok.apartSZ hi (ok.spanZ.inb hj)
  refine ⟨fun x hx => ?_, fun p k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [update_other _ _ _ _ (fun e => hx (.inr ⟨j, hj, e⟩))]; exact h.frame x hx
  · rw [update_other _ _ _ _ (by rw [off_eq]; exact hs (pos_lt p hk))]; exact h.slot p k hk
  · rw [update_other _ _ _ _ (by rw [st_eq]; exact hs (acc_lt hk))]; exact h.acc k hk
  · by_cases e : k = j
    · subst e; rw [update_same, Arith.Mont.upd_same]
    · rw [update_other _ _ _ _ (fun e' => e (ok.spanZ.inj ok.valid (by decide) hk hj e')),
        Arith.Mont.upd_other _ _ _ _ e]
      exact h.out k hk

end Mem

/-! ### Variables -/

/-- The variables that keep their value from the set-up to the end. -/
structure Fixed (J : Job) (v : Nat → U32) : Prop where
  htx : v «tx» = J.cx
  hn : v «n» = J.cn
  he : v «e» = J.ce
  hzero : v «zero» = 0
  hone : v «one» = 1
  hmo : v «mo» = J.rm
  hro : v «ro» = J.rr
  hbo : v «bo» = J.rx
  heo : v «eo» = J.ry
  hxo : v «xo» = J.off .X
  hyo : v «yo» = J.off .Y
  hoo : v «oo» = J.off .Z
  hao : v «ao» = J.off .A
  hto : v «to» = J.st
  htn : v «tn» = J.st + BitVec.ofNat 32 J.N
  hte : v «te» = J.st + BitVec.ofNat 32 (J.N + 1)
  hmp : v «mp» = J.cmp

/-- `Fixed` looks only at variables up to `te`, and at `mp`. -/
theorem Fixed.congr {v v' : Nat → U32} (h : ∀ j, j < 20 ∨ j = 24 → v' j = v j)
    (hF : J.Fixed v) : J.Fixed v' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [h _ (by decide)]; assumption)

/-- Assigning any other variable keeps the fixed ones. -/
theorem fixed_update {v : Nat → U32} {j : Nat} (hj : 20 ≤ j) (hj' : j ≠ 24) (x : U32) :
    J.Fixed (update v j x) ↔ J.Fixed v :=
  ⟨Fixed.congr (fun i hi => (update_other _ _ _ _ (by omega)).symm),
   Fixed.congr (fun i hi => update_other _ _ _ _ (by omega))⟩

/-- The variables one multiplication of the main loop keeps: the fixed
    ones, the iteration counter and its bounds, the selected slots `q.pa`,
    `q.pb`, `q.pd`, and the scanner `q.sc`. -/
structure Vars (J : Job) (vk vops vlast : U32) (q : Sel) (v : Nat → U32) : Prop where
  fixed : J.Fixed v
  hk : v «k» = vk
  hops : v «ops» = vops
  hlast : v «last» = vlast
  hpa : v «pa» = J.off q.pa
  hpb : v «pb» = J.off q.pb
  hpd : v «pd» = J.off q.pd
  hwi : v «wi» = q.sc.wi
  hnb : v «nb» = q.sc.nb
  hew : v «ew» = q.sc.ew
  htop : v «top» = q.sc.top

/-- `Vars` looks only at variables up to `par`, and at `k`. -/
theorem Vars.congr {vk vops vlast : U32} {q : Sel} {v v' : Nat → U32}
    (h : ∀ j, j < 33 ∨ j = 37 → v' j = v j) (hV : J.Vars vk vops vlast q v) :
    J.Vars vk vops vlast q v' := by
  obtain ⟨hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hV
  refine ⟨hF.congr (fun j hj => h j (by omega)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [h _ (by decide)]; assumption)

/-- Assigning a temporary or an inner loop variable keeps them. -/
theorem vars_update {vk vops vlast : U32} {q : Sel} {v : Nat → U32} {j : Nat} (hj : 33 ≤ j)
    (hj' : j ≠ 37) (x : U32) :
    J.Vars vk vops vlast q (update v j x) ↔ J.Vars vk vops vlast q v :=
  ⟨Vars.congr (fun i hi => (update_other _ _ _ _ (by omega)).symm),
   Vars.congr (fun i hi => update_other _ _ _ _ (by omega))⟩

/-- Symbolic execution of loop-free code: unfold `wp`, evaluate operands
    and comparisons, and resolve every variable lookup. -/
macro "estep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [wp, wpPre, Opd.eval_var32, Opd.eval_var64, Opd.eval_lit, State.set32_v32,
    State.set32_v64, State.set64_v32, State.set64_v64, State.set_mem, BinOp.eval, ShiftOp.eval,
    toNat_1, toNat_31, toNat_32, toNat_63, var_update, «z», «c», «s», «tx», «ty», «n», «e»,
    «jobs», «zero», «one», «rl», «sl», «mo», «ro», «bo», «eo», «xo», «yo», «oo», «ao», «to»,
    «tn», «te», «zo», «pa», «pb», «pd», «mp», «ops», «last», «wi», «nb», «ew», «top», «act»,
    «par», «ix», «w», «u», «j0», «k», «j1», «i», «j2», «j3», «j4», «j5», «j6», «bw», «uw»,
    «pr», «t», «cy», «th», «br», Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, ne_eq,
    not_false_eq_true, fixed_update, vars_update, ofNat_succ, loop_zero, loop_succ,
    Nat.zero_add, true_and, and_true, cmp_lt_true, cmp_lt_false, cmp_eq_true, cmp_eq_false,
    cmp_ne_true, cmp_ne_false, $ts,*])

/-! ### The multiplication (lines 115-202)

Operands in slots `q.pa` and `q.pb`, destination slot `q.pd`, accumulator
`T`. The operands are read before the destination is written, so the
destination may be an operand. -/

section Mul
variable (ok : J.Ok) (vk vops vlast : U32) (q : Sel) (G : Slot → Limbs) (Z : Limbs)
include ok

/-- Lines 124-135, the body of the multiply-accumulate loop. -/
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
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «bw» = vbw ∧
        σ.v64 «cy» = 0 ∧ J.Mem G T Z σ.mem)
      (.loop «j2» (.var «zero») (.var «n») macBody)
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «bw» = vbw ∧
        σ.v64 «cy» = (Arith.Mont.loop (macStep (G q.pa) vbw) 0 J.N (T, 0)).2 ∧
        J.Mem G (Arith.Mont.loop (macStep (G q.pa) vbw) 0 J.N (T, 0)).1 Z σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vk vops vlast q σ.v32 ∧ σ.v32 «i» = vi ∧
      σ.v64 «bw» = vbw ∧ σ.v32 «j2» = BitVec.ofNat 32 j ∧
      σ.v64 «cy» = (Arith.Mont.loop (macStep (G q.pa) vbw) 0 j (T, 0)).2 ∧
      J.Mem G (Arith.Mont.loop (macStep (G q.pa) vbw) 0 j (T, 0)).1 Z σ.mem) 0 J.N ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hi, hbw, hc, hm⟩
    estep [hV, hV.fixed.hzero, hi, hbw, hc, hm]
    rfl
  · intro j σ hj ⟨hV, hi, hbw, hjv, hc, hm⟩
    estep [hV.fixed.hn, hjv, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hV, hi, hbw, hjv, hc, hm⟩
    estep [macBody, hV, hV.hpa, hV.fixed.hto, hi, hbw, hjv, hc, hm.slot q.pa j hj,
      hm.acc j (Nat.le_of_lt hj), ok.inbG q.pa hj, rdG q.pa hj, ok.inbT (Nat.le_of_lt hj),
      rdT (Nat.le_of_lt hj), wrT (Nat.le_of_lt hj), macStep]
    exact hm.storeT ok (Nat.le_of_lt hj) _
  · intro σ ⟨hV, hi, hbw, hjv, hc, hm⟩
    exact ⟨hV, hi, hbw, hc, hm⟩

/-- Lines 153-165, the body of the reduction loop. -/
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
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «uw» = vuw ∧
        σ.v64 «th» = vth ∧ σ.v64 «cy» = c0 ∧ J.Mem G T Z σ.mem)
      (.loop «j3» (.var «one») (.var «n») redBody)
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧ σ.v32 «i» = vi ∧ σ.v64 «uw» = vuw ∧
        σ.v64 «th» = vth ∧
        σ.v64 «cy» = (Arith.Mont.loop (redStep J.M vuw) 1 (J.N - 1) (T, c0)).2 ∧
        J.Mem G (Arith.Mont.loop (redStep J.M vuw) 1 (J.N - 1) (T, c0)).1 Z σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vk vops vlast q σ.v32 ∧ σ.v32 «i» = vi ∧
      σ.v64 «uw» = vuw ∧ σ.v64 «th» = vth ∧ σ.v32 «j3» = BitVec.ofNat 32 (j + 1) ∧
      σ.v64 «cy» = (Arith.Mont.loop (redStep J.M vuw) 1 j (T, c0)).2 ∧
      J.Mem G (Arith.Mont.loop (redStep J.M vuw) 1 j (T, c0)).1 Z σ.mem) 1 (J.N - 1) ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hi, huw, hth, hc, hm⟩
    estep [hV, hV.fixed.hone, hi, huw, hth, hc, hm]
    rfl
  · intro j σ hj ⟨hV, hi, huw, hth, hjv, hc, hm⟩
    estep [hV.fixed.hn, hjv, ok.toNat_ofNat (by omega : j + 1 ≤ J.N)]
    exact ⟨by omega, show J.N = 1 + (J.N - 1) by omega⟩
  · intro j hj
    have hj1 : j + 1 < J.N := by omega
    refine Triple.block ?_
    intro σ ⟨hV, hi, huw, hth, hjv, hc, hm⟩
    estep [redBody, hV, hV.fixed.hmo, hV.fixed.hto, hi, huw, hth, hjv, hc, hm.readM ok hj1,
      hm.acc (j + 1) (Nat.le_of_lt hj1), ok.inbM hj1, rdM hj1, ok.inbT (Nat.le_of_lt hj1),
      rdT (Nat.le_of_lt hj1), add_ofNat_sub_one J.st (Nat.le_add_left 1 j), Nat.add_sub_cancel,
      ok.inbT (by omega : j ≤ J.N), wrT (by omega : j ≤ J.N), Nat.add_comm 1 j, redStep]
    exact hm.storeT ok (by omega) _
  · intro σ ⟨hV, hi, huw, hth, hjv, hc, hm⟩
    exact ⟨hV, hi, huw, hth, hc, hm⟩

/-- Lines 119-176, the body of the outer loop. -/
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
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧ σ.v32 «i» = BitVec.ofNat 32 j ∧ J.Mem G T Z σ.mem)
      outerBody
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧ σ.v32 «i» = BitVec.ofNat 32 j ∧
        J.Mem G (outerStep (G q.pa) (G q.pb) J.M J.cmp J.N j T) Z σ.mem) := by
  have hN : 1 ≤ J.N := by omega
  refine Triple.peel 4 ?_ (Triple.seq
    (mac_loop ok vk vops vlast q G Z T ((G q.pb j).setWidth 64) (BitVec.ofNat 32 j)) ?_)
  · intro σ ⟨hV, hi, hm⟩
    estep [outerBody, hV, hV.hpb, hi, hm, hm.slot q.pb j hj, ok.inbG q.pb hj, rdG q.pb hj]
  refine Triple.peel 15 ?_ (Triple.seq
    (red_loop ok vk vops vlast q G Z hN (macPhase (G q.pa) ((G q.pb j).setWidth 64) J.N T).1
      (((macPhase (G q.pa) ((G q.pb j).setWidth 64) J.N T).1 0 * J.cmp).setWidth 64)
      (macPhase (G q.pa) ((G q.pb j).setWidth 64) J.N T).2
      (((J.M 0).setWidth 64 *
          ((macPhase (G q.pa) ((G q.pb j).setWidth 64) J.N T).1 0 * J.cmp).setWidth 64 +
        ((macPhase (G q.pa) ((G q.pb j).setWidth 64) J.N T).1 0).setWidth 64) >>> (32 : Nat))
      (BitVec.ofNat 32 j)) ?_)
  · intro σ ⟨hV, hi, hbw, hc, hm⟩
    have hm1 := fun v => hm.storeT ok (Nat.le_refl J.N) v
    estep [hV, hV.fixed.htn, hV.fixed.hto, hV.fixed.hmo, hV.fixed.hmp, hi, hc,
      hm.acc J.N (Nat.le_refl _), ok.inbT (Nat.le_refl J.N), rdT (Nat.le_refl J.N),
      wrT (Nat.le_refl J.N), fun v => (hm1 v).readT0, fun v => (hm1 v).readM0 ok hN, ok.inbT0,
      rdT0, ok.inbM0 hN, rdM0 hN, macPhase]
    exact hm1 _
  · refine Triple.block ?_
    intro σ ⟨hV, hi, huw, hth, hc, hm⟩
    have hm1 := fun v => hm.storeT ok (Nat.sub_le J.N 1) v
    have hm2 := fun v v' => (hm1 v).storeT ok (Nat.le_refl J.N) v'
    estep [hV, hV.fixed.htn, hi, hth, hc, hm.acc J.N (Nat.le_refl _),
      ok.inbT (Nat.le_refl J.N), rdT (Nat.le_refl J.N), wrT (Nat.le_refl J.N),
      add_ofNat_sub_one J.st hN, ok.inbT (Nat.sub_le J.N 1), wrT (Nat.sub_le J.N 1),
      outerStep, redPhase]
    exact hm2 _ _

/-- The outer loop iterates `outerStep` over the limbs of the second operand. -/
theorem outer_loop (T : Limbs) :
    Triple J.env J.Rd J.Wr (fun σ => J.Vars vk vops vlast q σ.v32 ∧ J.Mem G T Z σ.mem)
      (.loop «i» (.var «zero») (.var «n») outerBody)
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧
        J.Mem G (Arith.Mont.loop (outerStep (G q.pa) (G q.pb) J.M J.cmp J.N) 0 J.N T) Z σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vk vops vlast q σ.v32 ∧
      σ.v32 «i» = BitVec.ofNat 32 j ∧
      J.Mem G (Arith.Mont.loop (outerStep (G q.pa) (G q.pb) J.M J.cmp J.N) 0 j T) Z σ.mem)
      0 J.N ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hm⟩
    estep [hV, hV.fixed.hzero, hm]
    rfl
  · intro j σ hj ⟨hV, hi, hm⟩
    estep [hV.fixed.hn, hi, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine (outer_step ok vk vops vlast q G Z hj _).post ?_
    intro σ ⟨hV, hi, hm⟩
    estep [hV, hi, hm]
  · intro σ ⟨hV, hi, hm⟩
    exact ⟨hV, hm⟩

/-- `for j1 := to; j1 < te; j1++ { s[j1] = 0 }` clears the accumulator. -/
theorem zero_loop (T : Limbs) :
    Triple J.env J.Rd J.Wr (fun σ => J.Vars vk vops vlast q σ.v32 ∧ J.Mem G T Z σ.mem)
      (.loop «j1» (.var «to») (.var «te») (.store «s» (.var «j1») (.lit 0)))
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧
        J.Mem G (Arith.Mont.loop (fun j t => upd t j 0) 0 (J.N + 1) T) Z σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vk vops vlast q σ.v32 ∧
      σ.v32 «j1» = J.st + BitVec.ofNat 32 j ∧
      J.Mem G (Arith.Mont.loop (fun j t => upd t j 0) 0 j T) Z σ.mem) J.st.toNat (J.N + 1)
      ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hm⟩
    estep [hV, hV.fixed.hto, hm, add_ofNat_zero]
  · intro j σ hj ⟨hV, hjv, hm⟩
    estep [hV.fixed.hte, hjv, ok.st_add hj, ok.st_add (Nat.le_refl _)]
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hV, hjv, hm⟩
    estep [hV, hjv, ok.inbT (Nat.le_of_lt_succ hj), wrT (Nat.le_of_lt_succ hj), add_ofNat_succ]
    exact hm.storeT ok (Nat.le_of_lt_succ hj) _
  · intro σ ⟨hV, hjv, hm⟩
    exact ⟨hV, hm⟩

/-- Lines 180-191, the body of the trial subtraction. -/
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
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧ σ.v64 «br» = 0 ∧ J.Mem (put G q.pd D) T Z σ.mem)
      (.loop «j4» (.var «zero») (.var «n») subBody)
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧
        σ.v64 «br» = (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).2 ∧
        J.Mem (put G q.pd (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).1) T Z σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vk vops vlast q σ.v32 ∧
      σ.v32 «j4» = BitVec.ofNat 32 j ∧
      σ.v64 «br» = (Arith.Mont.loop (subStep T J.M) 0 j (D, 0)).2 ∧
      J.Mem (put G q.pd (Arith.Mont.loop (subStep T J.M) 0 j (D, 0)).1) T Z σ.mem) 0 J.N
      ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hbr, hm⟩
    estep [hV, hV.fixed.hzero, hbr, hm]
    rfl
  · intro j σ hj ⟨hV, hjv, hbr, hm⟩
    estep [hV.fixed.hn, hjv, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hV, hjv, hbr, hm⟩
    estep [subBody, hV, hV.fixed.hto, hV.fixed.hmo, hV.hpd, hjv, hbr,
      hm.acc j (Nat.le_of_lt hj), hm.readM ok hj, ok.inbT (Nat.le_of_lt hj),
      rdT (Nat.le_of_lt hj), ok.inbM hj, rdM hj, ok.inbG q.pd hj, wrG q.pd hj, subStep]
    exact hm.storeD ok hj _
  · intro σ ⟨hV, hjv, hbr, hm⟩
    exact ⟨hV, hbr, hm⟩

/-- Lines 197-200, the body of the copy-back loop. -/
def copyBody : Stmt :=
  .bin .w32 «ix» .add (.var «to») (.var «j5») ;;
  .load «w» «s» (.var «ix») ;;
  .bin .w32 «ix» .add (.var «pd») (.var «j5») ;;
  .store «s» (.var «ix») (.var «w»)

/-- The copy-back loop writes the accumulator to the destination slot. -/
theorem copy_loop (T D : Limbs) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧ J.Mem (put G q.pd D) T Z σ.mem)
      (.loop «j5» (.var «zero») (.var «n») copyBody)
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧
        J.Mem (put G q.pd (Arith.Mont.loop (fun j d => upd d j (T j)) 0 J.N D)) T Z σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Vars vk vops vlast q σ.v32 ∧
      σ.v32 «j5» = BitVec.ofNat 32 j ∧
      J.Mem (put G q.pd (Arith.Mont.loop (fun j d => upd d j (T j)) 0 j D)) T Z σ.mem) 0 J.N
      ?_ ?_ ?_ ?_
  · intro σ ⟨hV, hm⟩
    estep [hV, hV.fixed.hzero, hm]
    rfl
  · intro j σ hj ⟨hV, hjv, hm⟩
    estep [hV.fixed.hn, hjv, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hV, hjv, hm⟩
    estep [copyBody, hV, hV.fixed.hto, hV.hpd, hjv, hm.acc j (Nat.le_of_lt hj),
      ok.inbT (Nat.le_of_lt hj), rdT (Nat.le_of_lt hj), ok.inbG q.pd hj, wrG q.pd hj]
    exact hm.storeD ok hj _
  · intro σ ⟨hV, hjv, hm⟩
    exact ⟨hV, hm⟩

/-- Lines 178-202: trial subtraction and conditional copy-back. -/
def finishCode : Stmt :=
  .assign .w64 «br» (.lit 0) ;;
  .loop «j4» (.var «zero») (.var «n») subBody ;;
  .load «w» «s» (.var «tn») ;;
  .narrow «u» (.var «br») ;;
  .ifThen .w32 .lt (.var «w») (.var «u») (.loop «j5» (.var «zero») (.var «n») copyBody)

/-- The conditional subtraction is `finish` on the destination slot. -/
theorem finish_triple (T D : Limbs) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧ J.Mem (put G q.pd D) T Z σ.mem) finishCode
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧
        J.Mem (put G q.pd (finish T J.M J.N D)) T Z σ.mem) := by
  refine Triple.peel 1 ?_ (Triple.seq (sub_loop ok vk vops vlast q G Z T D) ?_)
  · intro σ ⟨hV, hm⟩
    estep [finishCode, hV, hm]
  refine Triple.peel 2 (M := fun σ => J.Vars vk vops vlast q σ.v32 ∧ σ.v32 «w» = T J.N ∧
    σ.v32 «u» = (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).2.setWidth 32 ∧
    J.Mem (put G q.pd (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).1) T Z σ.mem) ?_ ?_
  · intro σ ⟨hV, hbr, hm⟩
    estep [hV, hV.fixed.htn, hbr, hm, hm.acc J.N (Nat.le_refl _), ok.inbT (Nat.le_refl J.N),
      rdT (Nat.le_refl J.N)]
  by_cases hlt : T J.N < (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).2.setWidth 32
  · have e : finish T J.M J.N D = Arith.Mont.loop (fun j d => upd d j (T j)) 0 J.N
        (Arith.Mont.loop (subStep T J.M) 0 J.N (D, 0)).1 := ite_eq_left hlt
    rw [e]
    refine Triple.ifThen
      (.pre (fun σ h => ⟨h.1.1, h.1.2.2.2⟩) (copy_loop ok vk vops vlast q G Z T _)) ?_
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

/-- Lines 115-202: one multiplication. -/
def mulCode : Stmt :=
  .loop «j1» (.var «to») (.var «te») (.store «s» (.var «j1») (.lit 0)) ;;
  .loop «i» (.var «zero») (.var «n») outerBody ;;
  finishCode

/-- One multiplication is the kernel's multiply step `J.mm` on the selected
    slots: it replaces the accumulator and slot `q.pd`. -/
theorem mul_triple (T : Limbs) :
    Triple J.env J.Rd J.Wr (fun σ => J.Vars vk vops vlast q σ.v32 ∧ J.Mem G T Z σ.mem) mulCode
      (fun σ => J.Vars vk vops vlast q σ.v32 ∧
        J.Mem (put G q.pd (J.mm (G q.pa) (G q.pb) T (G q.pd)).2)
          (J.mm (G q.pa) (G q.pb) T (G q.pd)).1 Z σ.mem) :=
  Triple.seq (zero_loop ok vk vops vlast q G Z T)
    (Triple.seq (outer_loop ok vk vops vlast q G Z _)
      (.pre (fun σ h => by rw [put_self]; exact h)
        (finish_triple ok vk vops vlast q G Z _ (G q.pd))))

end Mul

/-! ### The model's slots -/

theorem mulStep_get (f : MulFn) (pa' pb' pd' : Slot) (S : Slots) :
    (mulStep f pa' pb' pd' S).get =
      put S.get pd' (f (S.get pa') (S.get pb') S.T (S.get pd')).2 := by
  funext r; cases pd' <;> cases r <;> rfl

theorem expStep_act {f : MulFn} {y : Limbs} {vlast vk : U32} {g : ExpSt}
    (h : (expSel y vlast vk g.sc).act ≠ 0) :
    expStep f y vlast vk g =
      ⟨mulStep f (expSel y vlast vk g.sc).pa (expSel y vlast vk g.sc).pb
        (expSel y vlast vk g.sc).pd g.sl, (expSel y vlast vk g.sc).sc⟩ :=
  (Arith.Mont.expStep_of_sel f rfl).trans (ite_eq_left h)

theorem expStep_idle {f : MulFn} {y : Limbs} {vlast vk : U32} {g : ExpSt}
    (h : (expSel y vlast vk g.sc).act = 0) :
    expStep f y vlast vk g = ⟨g.sl, (expSel y vlast vk g.sc).sc⟩ :=
  (Arith.Mont.expStep_of_sel f rfl).trans (ite_eq_right (fun h' => h' h))

theorem expStep_sc (f : MulFn) (y : Limbs) (vlast vk : U32) (g : ExpSt) :
    (expStep f y vlast vk g).sc = (expSel y vlast vk g.sc).sc := by
  by_cases h : (expSel y vlast vk g.sc).act = 0
  · rw [expStep_idle h]
  · rw [expStep_act h]

/-- The scanner moves only on the even iterations between 2 and `last`. -/
theorem expSel_sc (y : Limbs) (vlast vk : U32) (sc : Scan) :
    (expSel y vlast vk sc).sc =
      if ¬ vk < 2 ∧ vk < vlast ∧ vk &&& 1 = 0 then scanStep y sc else sc := by
  unfold expSel
  by_cases h1 : vk < 2
  · rw [ite_eq_left h1, ite_eq_right (fun h : ¬ vk < 2 ∧ _ => h.1 h1)]
    split <;> rfl
  · rw [ite_eq_right h1]
    by_cases h3 : vk < vlast
    · rw [ite_eq_left h3]
      by_cases h4 : vk &&& 1 = 0
      · rw [ite_eq_left h4, ite_eq_left ⟨h1, h3, h4⟩]
      · rw [ite_eq_right h4, ite_eq_right (fun h : _ ∧ _ ∧ _ => h4 h.2.2)]
    · rw [ite_eq_right h3, ite_eq_right (fun h : _ ∧ _ ∧ _ => h3 h.2.1)]

/-! ### The main loop (lines 79-204) -/

/-- The scratch slots after the set-up loop and `s[oo] = 1`. -/
def init (J : Job) : Slots :=
  { Arith.Mont.loop (expInitStep J.X J.RR) 0 J.N J.sl0 with
    Z := upd (Arith.Mont.loop (expInitStep J.X J.RR) 0 J.N J.sl0).Z 0 1 }

/-- The model's main loop after `j` iterations. -/
def run (J : Job) (j : Nat) : ExpSt :=
  Arith.Mont.loop (fun r g => expStep J.mm J.Y (J.ce * 64 + 2) (BitVec.ofNat 32 r) g) 0 j
    ⟨J.init, ⟨J.ce, 0, 0, 0⟩⟩

theorem run_zero : J.run 0 = ⟨J.init, ⟨J.ce, 0, 0, 0⟩⟩ := rfl

theorem run_succ (j : Nat) :
    J.run (j + 1) = expStep J.mm J.Y (J.ce * 64 + 2) (BitVec.ofNat 32 j) (J.run j) := by
  unfold run; rw [loop_succ, Nat.zero_add]

private theorem sixtyfour : (64 : U32).toNat = 64 := rfl
private theorem two : (2 : U32).toNat = 2 := rfl

theorem Ok.last_toNat (ok : J.Ok) : (J.ce * 64 + 2).toNat = 64 * J.E + 2 := by
  have h := ok.ops32
  have e1 : (J.ce * 64).toNat = J.E * 64 :=
    (toNat_mul_lt (by rw [sixtyfour]; show J.E * 64 < _; omega)).trans (by rw [sixtyfour]; rfl)
  exact (toNat_add_lt (by rw [e1, two]; omega)).trans (by rw [e1, two]; omega)

theorem Ok.ops_toNat (ok : J.Ok) : (J.ce * 64 + 2 + 1).toNat = 64 * J.E + 3 := by
  have h := ok.ops32
  exact (toNat_add_lt (by rw [ok.last_toNat, one']; omega)).trans
    (by rw [ok.last_toNat, one'])

/-- Before iteration `j` the scanner has `32e - ⌊(j-1)/2⌋` exponent bits
    left. -/
theorem Ok.scan (ok : J.Ok) (j : Nat) (hj : j ≤ 64 * J.E + 3) :
    ScanInv J.Y (J.run j).sc (32 * J.E - (j - 1) / 2) := by
  have h32 := ok.ops32
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · show (0 : U32).toNat < 32; decide
    · show 32 * J.E + 0 = 32 * J.E - 0; omega
    · intro h; exact absurd h (by show ¬ 0 < (0 : U32).toNat; decide)
  | succ j ih =>
    have ih := ih (by omega)
    have hj32 : j < 2^32 := by omega
    have hpar : (BitVec.ofNat 32 j &&& (1 : U32) = 0) ↔ j % 2 = 0 := by
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        rwa [Arith.Mont.ofNat_and_one hj32] at this
      · intro h
        exact BitVec.eq_of_toNat_eq (by rw [Arith.Mont.ofNat_and_one hj32, h]; rfl)
    rw [run_succ, expStep_sc, expSel_sc]
    by_cases hc : ¬ BitVec.ofNat 32 j < 2 ∧ BitVec.ofNat 32 j < J.ce * 64 + 2 ∧
        BitVec.ofNat 32 j &&& 1 = 0
    · rw [ite_eq_left hc]
      rw [Arith.Mont.ofNat_lt_iff hj32, Arith.Mont.ofNat_lt_iff hj32, ok.last_toNat, hpar,
        two] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      have e : 32 * J.E - (j - 1) / 2 = (32 * J.E - (j + 1 - 1) / 2) + 1 := by omega
      rw [e] at ih
      exact (Arith.Mont.scanStep_inv (e := J.E) ih (by omega)).1
    · rw [ite_eq_right hc]
      rw [Arith.Mont.ofNat_lt_iff hj32, Arith.Mont.ofNat_lt_iff hj32, ok.last_toNat, hpar,
        two] at hc
      have e : 32 * J.E - (j + 1 - 1) / 2 = 32 * J.E - (j - 1) / 2 := by omega
      rw [e]; exact ih

/-- Lines 81-113: choose the operands of this iteration. -/
def selCode : Stmt :=
  .ifElse .w32 .lt (.var «k») (.lit 2) (
    .assign .w32 «pb» (.var «yo») ;;
    .ifElse .w32 .eq (.var «k») (.lit 0) (
      .assign .w32 «pa» (.var «xo») ;;
      .assign .w32 «pd» (.var «xo»)
    ) (
      .assign .w32 «pa» (.var «oo») ;;
      .assign .w32 «pd» (.var «ao»)
    )
  ) (
    .assign .w32 «pa» (.var «ao») ;;
    .assign .w32 «pd» (.var «ao») ;;
    .ifElse .w32 .lt (.var «k») (.var «last») (
      .bin .w32 «par» .and (.var «k») (.lit 1) ;;
      .ifElse .w32 .eq (.var «par») (.lit 0) (
        .ifThen .w32 .eq (.var «nb») (.lit 0) (
          .bin .w32 «wi» .sub (.var «wi») (.lit 1) ;;
          .bin .w32 «ix» .add (.var «eo») (.var «wi») ;;
          .load «ew» «c» (.var «ix») ;;
          .assign .w32 «nb» (.lit 32)
        ) ;;
        .shift .w32 «top» .shr (.var «ew») 31 ;;
        .shift .w32 «ew» .shl (.var «ew») 1 ;;
        .bin .w32 «nb» .sub (.var «nb») (.lit 1) ;;
        .assign .w32 «pb» (.var «ao»)
      ) (
        .assign .w32 «pb» (.var «xo») ;;
        .assign .w32 «act» (.var «top»)
      )
    ) (
      .assign .w32 «pb» (.var «oo»)
    )
  )

/-- Lines 80-203, the body of the main loop. -/
def stepCode : Stmt :=
  .assign .w32 «act» (.lit 1) ;;
  selCode ;;
  .ifThen .w32 .ne (.var «act») (.lit 0) mulCode

/-- One iteration of the main loop is `expStep` on the scratch and the
    scanner. `hscan`: if this iteration loads an exponent word, its index
    `wi - 1` is inside the exponent. -/
theorem step_triple (ok : J.Ok) (vk vops vlast : U32) (Z : Limbs) (g : ExpSt)
    (hscan : ¬ vk < 2 → vk < vlast → vk &&& 1 = 0 → g.sc.nb = 0 →
      1 ≤ g.sc.wi.toNat ∧ g.sc.wi.toNat ≤ J.E) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «k» = vk ∧ σ.v32 «ops» = vops ∧ σ.v32 «last» = vlast ∧
        σ.v32 «wi» = g.sc.wi ∧ σ.v32 «nb» = g.sc.nb ∧ σ.v32 «ew» = g.sc.ew ∧
        σ.v32 «top» = g.sc.top ∧ J.Mem g.sl.get g.sl.T Z σ.mem)
      stepCode
      (fun σ => J.Vars vk vops vlast (expSel J.Y vlast vk g.sc) σ.v32 ∧
        J.Mem (expStep J.mm J.Y vlast vk g).sl.get (expStep J.mm J.Y vlast vk g).sl.T Z σ.mem) := by
  refine Triple.peel 2 (M := fun σ => J.Fixed σ.v32 ∧ σ.v32 «k» = vk ∧ σ.v32 «ops» = vops ∧
    σ.v32 «last» = vlast ∧ σ.v32 «pa» = J.off (expSel J.Y vlast vk g.sc).pa ∧
    σ.v32 «pb» = J.off (expSel J.Y vlast vk g.sc).pb ∧
    σ.v32 «pd» = J.off (expSel J.Y vlast vk g.sc).pd ∧
    σ.v32 «wi» = (expSel J.Y vlast vk g.sc).sc.wi ∧ σ.v32 «nb» = (expSel J.Y vlast vk g.sc).sc.nb ∧
    σ.v32 «ew» = (expSel J.Y vlast vk g.sc).sc.ew ∧
    σ.v32 «top» = (expSel J.Y vlast vk g.sc).sc.top ∧
    σ.v32 «act» = (expSel J.Y vlast vk g.sc).act ∧ J.Mem g.sl.get g.sl.T Z σ.mem) ?_ ?_
  · -- the selection, one path at a time
    intro σ ⟨hF, hk, hops, hlast, hwi, hnb, hew, htop, hm⟩
    by_cases h1 : vk < 2
    · by_cases h2 : vk = 0
      · estep [stepCode, selCode, hF, hF.hxo, hF.hyo, hF.hoo, hF.hao, hk, hops, hlast, hwi, hnb,
          hew, htop, hm, h1, eq_true h2, expSel, true_implies, false_implies, not_true_eq_false,
          and_self]
      · estep [stepCode, selCode, hF, hF.hxo, hF.hyo, hF.hoo, hF.hao, hk, hops, hlast, hwi, hnb,
          hew, htop, hm, h1, h2, expSel, true_implies, false_implies, not_true_eq_false,
          and_self]
    · by_cases h3 : vk < vlast
      · by_cases h4 : vk &&& 1 = 0
        · by_cases h5 : g.sc.nb = 0
          · obtain ⟨hw1, hw2⟩ := hscan h1 h3 h4 h5
            have hj : (g.sc.wi - 1).toNat < J.E := by
              have := g.sc.wi.isLt
              rw [BitVec.toNat_sub, toNat_1]; omega
            have e : J.ry + (g.sc.wi - 1) = J.ry + BitVec.ofNat 32 (g.sc.wi - 1).toNat := by
              rw [ofNat_toNat]
            have hb : (J.ry + (g.sc.wi - 1)).toNat < J.env.len «c» := by
              rw [e]; exact ok.inbY (Nat.le_of_lt hj)
            have hr : J.Rd (J.env.addr «c» (J.ry + (g.sc.wi - 1))) := by
              rw [e]; exact rdY (Nat.le_of_lt hj)
            have hv : σ.mem (J.env.addr «c» (J.ry + (g.sc.wi - 1))) =
                J.Y (g.sc.wi - 1).toNat := by
              rw [e]; exact hm.readY ok (Nat.le_of_lt hj)
            estep [stepCode, selCode, hF, hF.hxo, hF.hyo, hF.hoo, hF.hao, hF.heo, hk, hops,
              hlast, hwi, hnb, hew, htop, hm, h1, h3, eq_true h4, eq_true h5, hb, hr, hv, expSel,
              scanStep, true_implies, false_implies, not_true_eq_false, and_self]
          · estep [stepCode, selCode, hF, hF.hxo, hF.hyo, hF.hoo, hF.hao, hF.heo, hk, hops,
              hlast, hwi, hnb, hew, htop, hm, h1, h3, eq_true h4, h5, expSel, scanStep,
              true_implies, false_implies, not_true_eq_false, and_self]
        · estep [stepCode, selCode, hF, hF.hxo, hF.hyo, hF.hoo, hF.hao, hk, hops, hlast, hwi,
            hnb, hew, htop, hm, h1, h3, h4, expSel, true_implies, false_implies,
            not_true_eq_false, and_self]
      · estep [stepCode, selCode, hF, hF.hxo, hF.hyo, hF.hoo, hF.hao, hk, hops, hlast, hwi, hnb,
          hew, htop, hm, h1, h3, expSel, true_implies, false_implies, not_true_eq_false,
          and_self]
  -- the multiplication, if `act != 0`
  by_cases hact : (expSel J.Y vlast vk g.sc).act = 0
  · rw [expStep_idle hact]
    refine Triple.ifThen ?_ ?_
    · intro σ ⟨⟨_, _, _, _, _, _, _, _, _, _, _, hA, _⟩, hc⟩
      simp only [Opd.eval_var32, Opd.eval_lit, cmp_ne_true] at hc
      exact absurd (hA.trans hact) hc
    · intro σ ⟨hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hm⟩ _
      exact ⟨⟨hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hm⟩
  · rw [expStep_act hact]
    refine Triple.ifThen ?_ ?_
    · refine ((mul_triple ok vk vops vlast (expSel J.Y vlast vk g.sc) g.sl.get Z g.sl.T).pre
        ?_).post ?_
      · intro σ ⟨⟨hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hm⟩, _⟩
        exact ⟨⟨hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hm⟩
      · intro σ ⟨hV, hm⟩
        refine ⟨hV, ?_⟩
        rw [mulStep_get]; exact hm
    · intro σ ⟨_, _, _, _, _, _, _, _, _, _, _, hA, _⟩ hc
      simp only [Opd.eval_var32, Opd.eval_lit, cmp_ne_false] at hc
      exact absurd (hA.symm.trans hc) hact

/-- The main loop iterates `expStep`. -/
theorem main_loop (ok : J.Ok) (Z : Limbs) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «ops» = J.ce * 64 + 2 + 1 ∧
        σ.v32 «last» = J.ce * 64 + 2 ∧ σ.v32 «wi» = J.ce ∧ σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧
        σ.v32 «top» = 0 ∧ J.Mem J.init.get J.init.T Z σ.mem)
      (.loop «k» (.var «zero») (.var «ops») stepCode)
      (fun σ => J.Fixed σ.v32 ∧
        J.Mem (J.run (J.ce * 64 + 2 + 1).toNat).sl.get (J.run (J.ce * 64 + 2 + 1).toNat).sl.T Z
          σ.mem) := by
  have h32 := ok.ops32
  have hops := ok.ops_toNat
  refine Triple.countFrom (fun j σ => J.Fixed σ.v32 ∧ σ.v32 «k» = BitVec.ofNat 32 j ∧
      σ.v32 «ops» = J.ce * 64 + 2 + 1 ∧ σ.v32 «last» = J.ce * 64 + 2 ∧
      σ.v32 «wi» = (J.run j).sc.wi ∧ σ.v32 «nb» = (J.run j).sc.nb ∧
      σ.v32 «ew» = (J.run j).sc.ew ∧ σ.v32 «top» = (J.run j).sc.top ∧
      J.Mem (J.run j).sl.get (J.run j).sl.T Z σ.mem) 0 (J.ce * 64 + 2 + 1).toNat ?_ ?_ ?_ ?_
  · intro σ ⟨hF, h1, h2, h3, h4, h5, h6, hm⟩
    estep [hF, hF.hzero, h1, h2, h3, h4, h5, h6, run_zero, hm]
    rfl
  · intro j σ hj ⟨hF, hk, h1, _⟩
    estep [hk, h1]
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  · intro j hj
    have hj32 : j < 2^32 := by omega
    refine (step_triple ok (BitVec.ofNat 32 j) (J.ce * 64 + 2 + 1) (J.ce * 64 + 2) Z (J.run j)
      ?_).post ?_
    · intro c1 c2 c3 c4
      rw [Arith.Mont.ofNat_lt_iff hj32] at c1 c2
      rw [ok.last_toNat] at c2
      rw [two] at c1
      have c3' := congrArg BitVec.toNat c3
      rw [Arith.Mont.ofNat_and_one hj32] at c3'
      have c3'' : j % 2 = 0 := c3'
      obtain ⟨_, hrem, _⟩ := ok.scan j (by omega)
      have c4' : (J.run j).sc.nb.toNat = 0 := by rw [c4]; rfl
      omega
    · intro σ ⟨hV, hm⟩
      estep [hV.fixed, hV.hk, hV.hops, hV.hlast, hV.hwi, hV.hnb, hV.hew, hV.htop, run_succ,
        expStep_sc, hm]
  · intro σ ⟨hF, _, _, _, _, _, _, _, hm⟩
    exact ⟨hF, hm⟩

/-! ### Set-up and copy-out -/

private theorem mem_congr {G G' : Slot → Limbs} {T Z : Limbs} {μ : Memory} (e : G = G')
    (h : J.Mem G T Z μ) : J.Mem G' T Z μ := e ▸ h

theorem sl0_get : J.sl0.get = J.G0 := by funext p; cases p <;> rfl

/-- The three stores of one iteration of the set-up loop. -/
theorem Mem.initStep (ok : J.Ok) {S : Slots} {Z : Limbs} {μ : Memory} (h : J.Mem S.get S.T Z μ)
    {j : Nat} (hj : j < J.N) (x r : Limbs) :
    J.Mem (expInitStep x r j S).get (expInitStep x r j S).T Z
      (update (update (update μ (J.env.addr «s» (J.off .X + BitVec.ofNat 32 j)) (x j))
        (J.env.addr «s» (J.off .Y + BitVec.ofNat 32 j)) (r j))
        (J.env.addr «s» (J.off .Z + BitVec.ofNat 32 j)) 0) :=
  mem_congr (by funext p; cases p <;> rfl)
    (((h.storeG ok .X hj (x j)).storeG ok .Y hj (r j)).storeG ok .Z hj 0)

/-- `s[oo] = 1`. -/
theorem Mem.setOne (ok : J.Ok) {S : Slots} {Z : Limbs} {μ : Memory} (h : J.Mem S.get S.T Z μ) :
    J.Mem ({ S with Z := upd S.Z 0 1 } : Slots).get S.T Z
      (update μ (J.env.addr «s» (J.off .Z)) 1) := by
  have h1 := h.storeG ok .Z ok.n1 1
  rw [add_ofNat_zero] at h1
  exact mem_congr (by funext p; cases p <;> rfl) h1

/-- Lines 63-72, the body of the set-up loop. -/
def initBody : Stmt :=
  .bin .w32 «ix» .add (.var «bo») (.var «j0») ;;
  .load «w» «c» (.var «ix») ;;
  .bin .w32 «ix» .add (.var «xo») (.var «j0») ;;
  .store «s» (.var «ix») (.var «w») ;;
  .bin .w32 «ix» .add (.var «ro») (.var «j0») ;;
  .load «w» «c» (.var «ix») ;;
  .bin .w32 «ix» .add (.var «yo») (.var «j0») ;;
  .store «s» (.var «ix») (.var «w») ;;
  .bin .w32 «ix» .add (.var «oo») (.var «j0») ;;
  .store «s» (.var «ix») (.lit 0)

/-- The set-up loop copies the base to `X` and `R² mod m` to `Y`, and
    clears `ONE`: it iterates `expInitStep`. -/
theorem init_loop (ok : J.Ok) (Z : Limbs) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧ σ.v32 «top» = 0 ∧
        J.Mem J.sl0.get J.sl0.T Z σ.mem)
      (.loop «j0» (.var «zero») (.var «n») initBody)
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧ σ.v32 «top» = 0 ∧
        J.Mem (Arith.Mont.loop (expInitStep J.X J.RR) 0 J.N J.sl0).get
          (Arith.Mont.loop (expInitStep J.X J.RR) 0 J.N J.sl0).T Z σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Fixed σ.v32 ∧ σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧
      σ.v32 «top» = 0 ∧ σ.v32 «j0» = BitVec.ofNat 32 j ∧
      J.Mem (Arith.Mont.loop (expInitStep J.X J.RR) 0 j J.sl0).get
        (Arith.Mont.loop (expInitStep J.X J.RR) 0 j J.sl0).T Z σ.mem) 0 J.N ?_ ?_ ?_ ?_
  · intro σ ⟨hF, h1, h2, h3, hm⟩
    estep [hF, hF.hzero, h1, h2, h3, hm]
    rfl
  · intro j σ hj ⟨hF, _, _, _, hjv, _⟩
    estep [hF.hn, hjv, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hF, h1, h2, h3, hjv, hm⟩
    have hm1 := fun v => hm.storeG ok .X hj v
    estep [initBody, hF, hF.hbo, hF.hxo, hF.hro, hF.hyo, hF.hoo, h1, h2, h3, hjv,
      hm.readX ok hj, ok.inbX hj, rdX hj, ok.inbG .X hj, wrG .X hj,
      fun v => (hm1 v).readRR ok hj, ok.inbRR hj, rdRR hj, ok.inbG .Y hj, wrG .Y hj,
      ok.inbG .Z hj, wrG .Z hj]
    exact hm.initStep ok hj J.X J.RR
  · intro σ ⟨hF, h1, h2, h3, hjv, hm⟩
    exact ⟨hF, h1, h2, h3, hm⟩

/-- Lines 207-210, the body of the copy-out loop. -/
def outBody : Stmt :=
  .bin .w32 «ix» .add (.var «ao») (.var «j6») ;;
  .load «w» «s» (.var «ix») ;;
  .bin .w32 «ix» .add (.var «zo») (.var «j6») ;;
  .store «z» (.var «ix») (.var «w»)

/-- The copy-out loop writes slot `A` to the output slot. -/
theorem out_loop (ok : J.Ok) (G : Slot → Limbs) (T Z : Limbs) :
    Triple J.env J.Rd J.Wr
      (fun σ => J.Fixed σ.v32 ∧ σ.v32 «zo» = J.oz ∧ J.Mem G T Z σ.mem)
      (.loop «j6» (.var «zero») (.var «n») outBody)
      (fun σ => J.Mem G T (Arith.Mont.loop (fun j d => upd d j (G .A j)) 0 J.N Z) σ.mem) := by
  refine Triple.countFrom (fun j σ => J.Fixed σ.v32 ∧ σ.v32 «zo» = J.oz ∧
      σ.v32 «j6» = BitVec.ofNat 32 j ∧
      J.Mem G T (Arith.Mont.loop (fun j d => upd d j (G .A j)) 0 j Z) σ.mem) 0 J.N ?_ ?_ ?_ ?_
  · intro σ ⟨hF, hzo, hm⟩
    estep [hF, hF.hzero, hzo, hm]
    rfl
  · intro j σ hj ⟨hF, hzo, hjv, hm⟩
    estep [hF.hn, hjv, ok.toNat_ofNat hj]
    rfl
  · intro j hj
    refine Triple.block ?_
    intro σ ⟨hF, hzo, hjv, hm⟩
    estep [outBody, hF, hF.hao, hzo, hjv, hm.slot .A j hj, ok.inbG .A hj, rdG .A hj,
      ok.inbZ hj, wrZ hj]
    exact hm.storeZ ok hj _
  · intro σ ⟨hF, hzo, hjv, hm⟩
    exact hm

/-- Lines 44-211: what a thread with a job executes. -/
def active : Stmt :=
  .bin .w32 «rl» .mul (.var «n») (.lit 3) ;;
  .bin .w32 «rl» .add (.var «rl») (.var «e») ;;
  .bin .w32 «rl» .add (.var «rl») (.lit 1) ;;
  .bin .w32 «mo» .mul (.var «tx») (.var «rl») ;;
  .bin .w32 «ro» .add (.var «mo») (.var «n») ;;
  .bin .w32 «bo» .add (.var «ro») (.var «n») ;;
  .bin .w32 «eo» .add (.var «bo») (.var «n») ;;
  .bin .w32 «ix» .add (.var «eo») (.var «e») ;;
  .load «mp» «c» (.var «ix») ;;
  .bin .w32 «sl» .mul (.var «n») (.lit 5) ;;
  .bin .w32 «sl» .add (.var «sl») (.lit 1) ;;
  .bin .w32 «xo» .mul (.var «tx») (.var «sl») ;;
  .bin .w32 «yo» .add (.var «xo») (.var «n») ;;
  .bin .w32 «oo» .add (.var «yo») (.var «n») ;;
  .bin .w32 «ao» .add (.var «oo») (.var «n») ;;
  .bin .w32 «to» .add (.var «ao») (.var «n») ;;
  .bin .w32 «tn» .add (.var «to») (.var «n») ;;
  .bin .w32 «te» .add (.var «tn») (.lit 1) ;;
  .loop «j0» (.var «zero») (.var «n») initBody ;;
  .store «s» (.var «oo») (.lit 1) ;;
  .bin .w32 «ops» .mul (.var «e») (.lit 64) ;;
  .bin .w32 «last» .add (.var «ops») (.lit 2) ;;
  .bin .w32 «ops» .add (.var «last») (.lit 1) ;;
  .assign .w32 «wi» (.var «e») ;;
  .loop «k» (.var «zero») (.var «ops») stepCode ;;
  .bin .w32 «zo» .mul (.var «tx») (.var «n») ;;
  .loop «j6» (.var «zero») (.var «n») outBody

/-- The guarded part of the body is `montExp` on the thread's record. -/
theorem active_triple (ok : J.Ok) :
    Triple J.env J.Rd J.Wr
      (fun σ => σ.v32 «tx» = J.cx ∧ σ.v32 «n» = J.cn ∧ σ.v32 «e» = J.ce ∧ σ.v32 «zero» = 0 ∧
        σ.v32 «one» = 1 ∧ σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧ σ.v32 «top» = 0 ∧ σ.mem = J.mem)
      active
      (fun σ => ∃ G T, J.Mem G T (montExp J.mm J.X J.RR J.Y J.N J.ce J.sl0 J.Z0) σ.mem) := by
  refine Triple.peel 18 ?_ (Triple.seq (init_loop ok J.Z0) (Triple.peel 5 ?_
    (Triple.seq (main_loop ok J.Z0) (Triple.peel 1 ?_
      ((out_loop ok (J.run (J.ce * 64 + 2 + 1).toNat).sl.get
        (J.run (J.ce * 64 + 2 + 1).toNat).sl.T J.Z0).post ?_)))))
  · -- the offsets and `mp`
    intro σ ⟨htx, hn, he, hzero, hone, hnb, hew, htop, hmem⟩
    have hb : (J.cx * (J.cn * 3 + J.ce + 1) + J.cn + J.cn + J.cn + J.ce).toNat <
        J.env.len «c» := by
      have := ok.inbY (Nat.le_refl J.E); rwa [ofNat_E] at this
    have hr : J.Rd (J.env.addr «c» (J.cx * (J.cn * 3 + J.ce + 1) + J.cn + J.cn + J.cn + J.ce)) := by
      have := rdY (J := J) (Nat.le_refl J.E); rwa [ofNat_E] at this
    estep [active, htx, hn, he, hzero, hone, hnb, hew, htop, hmem, hb, hr]
    refine ⟨?_, ?_⟩
    · constructor <;>
        estep [htx, hn, he, hzero, hone, hmem, Job.rm, Job.rr, Job.rx, Job.ry, Job.sx, Job.off,
          Job.st, Job.cmp, ofNat_N]
      rw [← ofNat_succ, ofNat_N, ← BitVec.add_assoc]
    · rw [sl0_get]; exact Mem.init
  · -- `s[oo] = 1` and the operation count
    intro σ ⟨hF, hnb, hew, htop, hm⟩
    have hb : (J.off .Z).toNat < J.env.len «s» := by
      have := ok.inbG .Z ok.n1; rwa [add_ofNat_zero] at this
    have hw : J.Wr (J.env.addr «s» (J.off .Z)) := by
      have := wrG (J := J) .Z ok.n1; rwa [add_ofNat_zero] at this
    estep [hF, hF.hoo, hF.he, hnb, hew, htop, hb, hw]
    exact hm.setOne ok
  · -- `zo = tx * n`
    intro σ ⟨hF, hm⟩
    estep [hF, hF.htx, hF.hn, hm, Job.oz]
  · intro σ hm
    exact ⟨_, _, hm⟩

end Job

/-- **Source level.** Run the body of `MontExp` with coordinates `tx`,
    `ty` and parameters `n`, `e`, `jobs` from memory `J.mem`. If the thread
    has a job (`ty = 0` and `tx < jobs`) and the contract `J.Ok` holds, the
    body terminates without a bounds fault, loads only `J.Rd`, stores only
    `J.Wr`, and leaves a memory that differs from `J.mem` only in the
    thread's scratch and output slot; the output slot holds the result of
    `montExp`, with the kernel's multiply step, on the limbs of the
    thread's record. A thread without a job terminates without touching
    memory. -/
theorem body_triple (J : Job) (vy vjobs : U32)
    (ok : vy = 0 → J.cx.toNat < vjobs.toNat → J.Ok) :
    Triple J.env (fun x => (vy = 0 ∧ J.cx.toNat < vjobs.toNat) ∧ J.Rd x)
      (fun x => (vy = 0 ∧ J.cx.toNat < vjobs.toNat) ∧ J.Wr x)
      (fun σ => σ.v32 «tx» = J.cx ∧ σ.v32 «ty» = vy ∧ σ.v32 «n» = J.cn ∧ σ.v32 «e» = J.ce ∧
        σ.v32 «jobs» = vjobs ∧ σ.mem = J.mem)
      body
      (fun σ =>
        (vy = 0 → J.cx.toNat < vjobs.toNat →
          ∃ G T, J.Mem G T (montExp J.mm J.X J.RR J.Y J.N J.ce J.sl0 J.Z0) σ.mem) ∧
        (¬ (vy = 0 ∧ J.cx.toNat < vjobs.toNat) → σ.mem = J.mem)) := by
  refine Triple.peel 38 (M := fun σ => σ.v32 «tx» = J.cx ∧ σ.v32 «ty» = vy ∧
    σ.v32 «n» = J.cn ∧ σ.v32 «e» = J.ce ∧ σ.v32 «jobs» = vjobs ∧ σ.v32 «zero» = 0 ∧
    σ.v32 «one» = 1 ∧ σ.v32 «nb» = 0 ∧ σ.v32 «ew» = 0 ∧ σ.v32 «top» = 0 ∧ σ.mem = J.mem) ?_
    (Triple.ifThen (Triple.ifThen ?_ ?_) ?_)
  · intro σ ⟨htx, hty, hn, he, hjobs, hmem⟩
    estep [body, htx, hty, hn, he, hjobs, hmem]
  · -- the thread has a job
    intro σ ⟨⟨⟨htx, hty, hn, he, hjobs, hzero, hone, hnb, hew, htop, hmem⟩, c1⟩, c2⟩
    have hy : vy = 0 := by simpa [Cmp.eval, hty] using c1
    have hx : J.cx.toNat < vjobs.toNat := by simpa [Cmp.eval, htx, hjobs] using c2
    obtain ⟨tr, σ', hr, hw, hq⟩ :=
      Job.active_triple (ok hy hx) σ ⟨htx, hn, he, hzero, hone, hnb, hew, htop, hmem⟩
    exact ⟨tr, σ', hr, hw.mono (fun _ h => ⟨⟨hy, hx⟩, h⟩) (fun _ h => ⟨⟨hy, hx⟩, h⟩),
      fun _ _ => hq, fun h => absurd ⟨hy, hx⟩ h⟩
  · -- `tx` is not a job
    intro σ ⟨⟨htx, hty, hn, he, hjobs, hzero, hone, hnb, hew, htop, hmem⟩, _⟩ c2
    have : ¬ J.cx.toNat < vjobs.toNat := by simpa [Cmp.eval, htx, hjobs] using c2
    exact ⟨fun _ h => absurd h this, fun _ => hmem⟩
  · -- `ty` is not row 0
    intro σ ⟨htx, hty, hn, he, hjobs, hzero, hone, hnb, hew, htop, hmem⟩ c1
    have : ¬ vy = 0 := by simpa [Cmp.eval, hty] using c1
    exact ⟨fun h _ => absurd h this, fun _ => hmem⟩

end Kern.MontExp
