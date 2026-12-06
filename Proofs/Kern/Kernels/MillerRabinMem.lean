import Proofs.Kern.Kernels.MontExpBody
import Proofs.Kern.Ast.MillerRabin
import Proofs.Arith.Mont.MillerRabin

/-! One thread of `MillerRabin`: its records, its footprint and its memory.

    func MillerRabin(tx, ty uint32, v, p, c, s []uint32, n, pairs uint32)

A working thread `tx` reads pair record `tx` of `p` (`n+1` words: a
candidate number, then a base), the candidate record of `c` that the pair
names (`4n+2` words: `N`, `R² mod N`, `R mod N`, `q`, `mp`, `k`), and its
scratch in `s` (`5n+1` words: slots `X`, `Y`, `NM1`, `A` and the
accumulator `T`); it writes its scratch and `v[tx]`. The candidate number
is a word of memory, so the candidate record's place is too (`Job.cand`,
`Job.rm`).

This file has the layout contract of one thread (`Job.Ok`), the offsets the
kernel computes, the footprint (`Job.Rd`, `Job.Wr`), the description of
memory during the computation (`Job.Mem`), and the variables that keep
their values (`Job.Fixed`, `Job.Vars`). Line numbers refer to
`src/math/big/_gen/kernels/millerrabin.go`. -/
namespace Kern.MillerRabin
open Arith.Mont (Limbs upd montMulCore Slot Slots Scan Sel MulFn millerRabin)
open Kern.Mont Ast.MillerRabin
open Kern.MontExp (put put_same put_put)

/-- What one working thread of a launch sees: the buffers, the memory at
    the start of the launch, its `tx`, and the parameter `n`. -/
structure Job where
  env : BufEnv
  mem : Memory
  cx : U32
  cn : U32

namespace Job
variable (J : Job)

/-- Limbs per number. -/
def N : Nat := J.cn.toNat

/-- Words per pair record of `p`, per candidate record of `c` and per
    thread's scratch in `s`. -/
def PL : Nat := J.N + 1
def RL : Nat := 4 * J.N + 2
def SL : Nat := 5 * J.N + 1

/-- The offsets the kernel computes: of the pair record and of its base in
    `p`; of the candidate record, that is of `N`, and of `R² mod N`,
    `R mod N` and `q` in `c`; of the thread's scratch in `s`, its four slots
    and its accumulator. `cand` is the candidate number the pair names. -/
def rp : U32 := J.cx * (J.cn + 1)
def rx : U32 := J.rp + 1
def cand : U32 := J.mem (J.env.addr «p» J.rp)
def rm : U32 := J.cand * (J.cn * 4 + 2)
def rr : U32 := J.rm + J.cn
def rf : U32 := J.rr + J.cn
def rq : U32 := J.rf + J.cn
def sx : U32 := J.cx * (J.cn * 5 + 1)
def off : Slot → U32
  | .X => J.sx
  | .Y => J.sx + J.cn
  | .Z => J.sx + J.cn + J.cn
  | .A => J.sx + J.cn + J.cn + J.cn
def sT : U32 := J.sx + J.cn + J.cn + J.cn + J.cn

/-- The candidate record's `mp` and `k`. -/
def cmp : U32 := J.mem (J.env.addr «c» (J.rq + J.cn))
def ck : U32 := J.mem (J.env.addr «c» (J.rq + J.cn + 1))

/-- Position of a slot in the thread's scratch. -/
def pos : Slot → Nat
  | .X => 0
  | .Y => J.N
  | .Z => J.N + J.N
  | .A => J.N + J.N + J.N

/-- The base of the pair, and the candidate record: `N`, `R² mod N`,
    `R mod N` and `q`. -/
def X : Limbs := limbs J.env J.mem «p» J.rx
def M : Limbs := limbs J.env J.mem «c» J.rm
def RR : Limbs := limbs J.env J.mem «c» J.rr
def F : Limbs := limbs J.env J.mem «c» J.rf
def Q : Limbs := limbs J.env J.mem «c» J.rq

/-- The scratch slots and the accumulator as found. -/
def G0 (r : Slot) : Limbs := limbs J.env J.mem «s» (J.off r)
def T0 : Limbs := limbs J.env J.mem «s» J.sT
def sl0 : Slots := ⟨J.G0 .X, J.G0 .Y, J.G0 .Z, J.G0 .A, J.T0⟩

/-- The kernel's multiply step for this candidate. -/
def mm : MulFn := fun a b t d => montMulCore a b J.M J.cmp J.N t d

/-- The word the arithmetic model stores in `v[tx]`. -/
def verdict : U32 := millerRabin J.mm J.X J.RR J.F J.Q J.M J.ck J.N J.sl0

/-- The thread's scratch. -/
def Scr (x : Addr) : Prop := InSpan J.env «s» J.sx J.SL x

/-- Cells the thread loads: its pair record, its candidate record and its
    scratch. -/
def Rd (x : Addr) : Prop :=
  InSpan J.env «p» J.rp J.PL x ∨ InSpan J.env «c» J.rm J.RL x ∨ J.Scr x

/-- Cells the thread stores: its scratch and `v[tx]`. -/
def Wr (x : Addr) : Prop := J.Scr x ∨ x = J.env.addr «v» J.cx

/-- The contract of a working thread: layout only. `lenC` says that the
    candidate number found in the pair record names a record inside `c`. -/
structure Ok : Prop where
  valid : J.env.Valid 4
  /-- `v[tx]` exists; the pair record lies in `p`, the candidate record in
      `c`, the scratch in `s` -/
  lenV : J.cx.toNat < J.env.len «v»
  lenP : (J.cx.toNat + 1) * J.PL ≤ J.env.len «p»
  lenC : (J.cand.toNat + 1) * J.RL ≤ J.env.len «c»
  lenS : (J.cx.toNat + 1) * J.SL ≤ J.env.len «s»
  /-- indices fit in a u32 -/
  p32 : J.env.len «p» ≤ 2^32
  c32 : J.env.len «c» ≤ 2^32
  s32 : J.env.len «s» < 2^32
  /-- the scratch buffer does not overlap the buffers read -/
  apartSP : Apart J.env «s» «p»
  apartSC : Apart J.env «s» «c»

variable {J}

/-! ### Offsets -/

theorem ofNat_N : BitVec.ofNat 32 J.N = J.cn := ofNat_toNat _

/-- `a + n + j` as an index from `a`. -/
theorem add_cn (a : U32) (j : Nat) :
    a + J.cn + BitVec.ofNat 32 j = a + BitVec.ofNat 32 (J.N + j) := by
  rw [BitVec.ofNat_add, ofNat_N, BitVec.add_assoc]

theorem off_eq (r : Slot) (j : Nat) :
    J.off r + BitVec.ofNat 32 j = J.sx + BitVec.ofNat 32 (J.pos r + j) := by
  cases r
  · show J.sx + _ = J.sx + BitVec.ofNat 32 (0 + j); rw [Nat.zero_add]
  · exact add_cn _ _
  · show J.sx + J.cn + J.cn + _ = J.sx + BitVec.ofNat 32 (J.N + J.N + j)
    rw [add_cn, add_cn, Nat.add_assoc]
  · show J.sx + J.cn + J.cn + J.cn + _ = J.sx + BitVec.ofNat 32 (J.N + J.N + J.N + j)
    simp only [add_cn, Nat.add_assoc]

theorem sT_eq (j : Nat) :
    J.sT + BitVec.ofNat 32 j = J.sx + BitVec.ofNat 32 (J.N + J.N + J.N + J.N + j) := by
  show J.sx + J.cn + J.cn + J.cn + J.cn + _ = _
  simp only [add_cn, Nat.add_assoc]

theorem rx_eq (j : Nat) : J.rx + BitVec.ofNat 32 j = J.rp + BitVec.ofNat 32 (1 + j) := by
  show J.rp + BitVec.ofNat 32 1 + _ = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem rr_eq (j : Nat) : J.rr + BitVec.ofNat 32 j = J.rm + BitVec.ofNat 32 (J.N + j) :=
  add_cn _ _

theorem rf_eq (j : Nat) : J.rf + BitVec.ofNat 32 j = J.rm + BitVec.ofNat 32 (J.N + J.N + j) := by
  show J.rm + J.cn + J.cn + _ = _
  rw [add_cn, add_cn, Nat.add_assoc]

theorem rq_eq (j : Nat) :
    J.rq + BitVec.ofNat 32 j = J.rm + BitVec.ofNat 32 (J.N + J.N + J.N + j) := by
  show J.rm + J.cn + J.cn + J.cn + _ = _
  simp only [add_cn, Nat.add_assoc]

theorem pos_lt (r : Slot) {j : Nat} (hj : j < J.N) : J.pos r + j < J.SL := by
  cases r <;> simp only [pos, SL] <;> omega

theorem acc_lt {j : Nat} (hj : j ≤ J.N) : J.N + J.N + J.N + J.N + j < J.SL := by
  simp only [SL]; omega

/-- Different slot elements have different positions. -/
theorem pos_inj {r r' : Slot} {j k : Nat} (hj : j < J.N) (hk : k < J.N)
    (h : J.pos r + j = J.pos r' + k) : r = r' ∧ j = k := by
  cases r <;> cases r' <;> simp only [pos] at h <;> first | exact ⟨rfl, by omega⟩ | omega

theorem pos_ne_acc (r : Slot) {j k : Nat} (hj : j < J.N) :
    J.pos r + j ≠ J.N + J.N + J.N + J.N + k := by
  cases r <;> simp only [pos] <;> omega

/-! ### Spans -/

private theorem two : (2 : U32).toNat = 2 := rfl
private theorem four : (4 : U32).toNat = 4 := rfl
private theorem five : (5 : U32).toNat = 5 := rfl

/-- `n` is a u32 with room to spare. -/
theorem Ok.n32 (ok : J.Ok) : J.N + 1 < 2^32 := by
  have h := ok.lenS
  have h32 := ok.s32
  rw [Nat.succ_mul] at h
  have hSL : J.SL = 5 * J.N + 1 := rfl
  omega

theorem Ok.rp_toNat (ok : J.Ok) : J.rp.toNat = J.cx.toNat * J.PL := by
  have h := ok.lenP
  have h32 := ok.p32
  have hn := ok.n32
  rw [Nat.succ_mul] at h
  have hPL : J.PL = J.N + 1 := rfl
  have e1 : (J.cn + 1).toNat = J.PL :=
    (toNat_add_lt (by rw [toNat_1]; show J.N + 1 < _; omega)).trans (by rw [toNat_1]; rfl)
  exact (toNat_mul_lt (by rw [e1]; omega)).trans (by rw [e1])

theorem Ok.spanP (ok : J.Ok) : Span J.env «p» J.rp J.PL := by
  have h := ok.lenP
  have h32 := ok.p32
  rw [Nat.succ_mul] at h
  exact ⟨by rw [ok.rp_toNat]; exact h, by rw [ok.rp_toNat]; omega⟩

theorem Ok.rm_toNat (ok : J.Ok) : J.rm.toNat = J.cand.toNat * J.RL := by
  have h := ok.lenC
  have h32 := ok.c32
  rw [Nat.succ_mul] at h
  have hRL : J.RL = 4 * J.N + 2 := rfl
  have e1 : (J.cn * 4).toNat = J.N * 4 :=
    (toNat_mul_lt (by rw [four]; show J.N * 4 < _; omega)).trans (by rw [four]; rfl)
  have e2 : (J.cn * 4 + 2).toNat = J.RL :=
    (toNat_add_lt (by rw [e1, two]; omega)).trans (by rw [e1, two]; omega)
  exact (toNat_mul_lt (by rw [e2]; omega)).trans (by rw [e2])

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
    (toNat_add_lt (by rw [e1, toNat_1]; omega)).trans (by rw [e1, toNat_1]; omega)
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

/-- A loop counter up to `n` is its own u32. -/
theorem Ok.toNat_ofNat (ok : J.Ok) {j : Nat} (hj : j ≤ J.N) : (BitVec.ofNat 32 j).toNat = j := by
  have := ok.n32
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- The accumulator indices up to and including the end `te` do not wrap. -/
theorem Ok.sT_add (ok : J.Ok) {k : Nat} (hk : k ≤ J.N + 1) :
    (J.sT + BitVec.ofNat 32 k).toNat = J.sT.toNat + k := by
  have h := ok.sx_end
  have hSL : J.SL = 5 * J.N + 1 := rfl
  have key : ∀ i, i ≤ J.SL → (J.sx + BitVec.ofNat 32 i).toNat = J.sx.toNat + i := by
    intro i hi
    have e : (BitVec.ofNat 32 i).toNat = i := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact (toNat_add_lt (by rw [e]; omega)).trans (by rw [e])
  have e0 := key (J.N + J.N + J.N + J.N + 0) (by omega)
  rw [← sT_eq, add_ofNat_zero] at e0
  rw [sT_eq, key _ (by omega), e0]; omega

/-! ### Footprint membership and bounds -/

theorem Ok.inbG (ok : J.Ok) (r : Slot) {j : Nat} (hj : j < J.N) :
    (J.off r + BitVec.ofNat 32 j).toNat < J.env.len «s» := by
  rw [off_eq]; exact ok.spanS.inb (pos_lt r hj)
theorem rdG (r : Slot) {j : Nat} (hj : j < J.N) :
    J.Rd (J.env.addr «s» (J.off r + BitVec.ofNat 32 j)) :=
  .inr (.inr ⟨_, pos_lt r hj, by rw [off_eq]⟩)
theorem wrG (r : Slot) {j : Nat} (hj : j < J.N) :
    J.Wr (J.env.addr «s» (J.off r + BitVec.ofNat 32 j)) :=
  .inl ⟨_, pos_lt r hj, by rw [off_eq]⟩

theorem Ok.inbT (ok : J.Ok) {j : Nat} (hj : j ≤ J.N) :
    (J.sT + BitVec.ofNat 32 j).toNat < J.env.len «s» := by
  rw [sT_eq]; exact ok.spanS.inb (acc_lt hj)
theorem rdT {j : Nat} (hj : j ≤ J.N) : J.Rd (J.env.addr «s» (J.sT + BitVec.ofNat 32 j)) :=
  .inr (.inr ⟨_, acc_lt hj, by rw [sT_eq]⟩)
theorem wrT {j : Nat} (hj : j ≤ J.N) : J.Wr (J.env.addr «s» (J.sT + BitVec.ofNat 32 j)) :=
  .inl ⟨_, acc_lt hj, by rw [sT_eq]⟩

theorem Ok.inbT0 (ok : J.Ok) : J.sT.toNat < J.env.len «s» := by
  have := ok.inbT (Nat.zero_le J.N)
  rwa [add_ofNat_zero] at this
theorem rdT0 : J.Rd (J.env.addr «s» J.sT) := by
  have := rdT (J := J) (Nat.zero_le J.N)
  rwa [add_ofNat_zero] at this

/-- The pair record: word 0 is the candidate number, then the base. -/
theorem Ok.inbP0 (ok : J.Ok) : J.rp.toNat < J.env.len «p» := by
  have := ok.spanP.inb (show 0 < J.PL from Nat.succ_pos _)
  rwa [add_ofNat_zero] at this
theorem rdP0 : J.Rd (J.env.addr «p» J.rp) :=
  .inl ⟨0, Nat.succ_pos _, by rw [add_ofNat_zero]⟩

private theorem x_lt {j : Nat} (hj : j < J.N) : 1 + j < J.PL := by simp only [PL]; omega

theorem Ok.inbX (ok : J.Ok) {j : Nat} (hj : j < J.N) :
    (J.rx + BitVec.ofNat 32 j).toNat < J.env.len «p» := by
  rw [rx_eq]; exact ok.spanP.inb (x_lt hj)
theorem rdX {j : Nat} (hj : j < J.N) : J.Rd (J.env.addr «p» (J.rx + BitVec.ofNat 32 j)) :=
  .inl ⟨_, x_lt hj, by rw [rx_eq]⟩

private theorem m_lt {j : Nat} (hj : j < J.N) : j < J.RL := by simp only [RL]; omega
private theorem rr_lt {j : Nat} (hj : j < J.N) : J.N + j < J.RL := by simp only [RL]; omega
private theorem rf_lt {j : Nat} (hj : j < J.N) : J.N + J.N + j < J.RL := by simp only [RL]; omega
private theorem rq_lt {j : Nat} (hj : j ≤ J.N + 1) : J.N + J.N + J.N + j < J.RL := by
  simp only [RL]; omega

theorem Ok.inbM (ok : J.Ok) {j : Nat} (hj : j < J.N) :
    (J.rm + BitVec.ofNat 32 j).toNat < J.env.len «c» := ok.spanC.inb (m_lt hj)
theorem rdM {j : Nat} (hj : j < J.N) : J.Rd (J.env.addr «c» (J.rm + BitVec.ofNat 32 j)) :=
  .inr (.inl ⟨j, m_lt hj, rfl⟩)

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
  .inr (.inl ⟨_, rr_lt hj, by rw [rr_eq]⟩)

theorem Ok.inbF (ok : J.Ok) {j : Nat} (hj : j < J.N) :
    (J.rf + BitVec.ofNat 32 j).toNat < J.env.len «c» := by
  rw [rf_eq]; exact ok.spanC.inb (rf_lt hj)
theorem rdF {j : Nat} (hj : j < J.N) : J.Rd (J.env.addr «c» (J.rf + BitVec.ofNat 32 j)) :=
  .inr (.inl ⟨_, rf_lt hj, by rw [rf_eq]⟩)

/-- Limb `j` of `q`; `j = n` is the record's `mp` and `j = n+1` its `k`. -/
theorem Ok.inbQ (ok : J.Ok) {j : Nat} (hj : j ≤ J.N + 1) :
    (J.rq + BitVec.ofNat 32 j).toNat < J.env.len «c» := by
  rw [rq_eq]; exact ok.spanC.inb (rq_lt hj)
theorem rdQ {j : Nat} (hj : j ≤ J.N + 1) : J.Rd (J.env.addr «c» (J.rq + BitVec.ofNat 32 j)) :=
  .inr (.inl ⟨_, rq_lt hj, by rw [rq_eq]⟩)

theorem wrV : J.Wr (J.env.addr «v» J.cx) := .inr rfl

/-! ### Memory during the round -/

/-- The memory of a working thread before it stores its verdict: unchanged
    outside its scratch, with scratch slots `G` and accumulator `T`. -/
structure Mem (J : Job) (G : Slot → Limbs) (T : Limbs) (μ : Memory) : Prop where
  frame : ∀ x, ¬ J.Scr x → μ x = J.mem x
  slot : ∀ r j, j < J.N → μ (J.env.addr «s» (J.off r + BitVec.ofNat 32 j)) = G r j
  acc : ∀ j, j ≤ J.N → μ (J.env.addr «s» (J.sT + BitVec.ofNat 32 j)) = T j

namespace Mem
variable {G : Slot → Limbs} {T : Limbs} {μ : Memory}

/-- The initial memory. -/
theorem init : J.Mem J.G0 J.T0 J.mem :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- A word of the pair record still has its initial value. -/
theorem readP (ok : J.Ok) (h : J.Mem G T μ) {i : Nat} (hi : i < J.PL) :
    μ (J.env.addr «p» (J.rp + BitVec.ofNat 32 i)) =
      J.mem (J.env.addr «p» (J.rp + BitVec.ofNat 32 i)) := by
  refine h.frame _ ?_
  rintro ⟨k, hk, e⟩
  exact ok.spanS.apart ok.apartSP hk (ok.spanP.inb hi) e.symm

/-- A word of the candidate record still has its initial value. -/
theorem readC (ok : J.Ok) (h : J.Mem G T μ) {i : Nat} (hi : i < J.RL) :
    μ (J.env.addr «c» (J.rm + BitVec.ofNat 32 i)) =
      J.mem (J.env.addr «c» (J.rm + BitVec.ofNat 32 i)) := by
  refine h.frame _ ?_
  rintro ⟨k, hk, e⟩
  exact ok.spanS.apart ok.apartSC hk (ok.spanC.inb hi) e.symm

theorem readX (ok : J.Ok) (h : J.Mem G T μ) {j : Nat} (hj : j < J.N) :
    μ (J.env.addr «p» (J.rx + BitVec.ofNat 32 j)) = J.X j := by
  show _ = J.mem (J.env.addr «p» (J.rx + BitVec.ofNat 32 j))
  rw [rx_eq]; exact h.readP ok (x_lt hj)

theorem readM (ok : J.Ok) (h : J.Mem G T μ) {j : Nat} (hj : j < J.N) :
    μ (J.env.addr «c» (J.rm + BitVec.ofNat 32 j)) = J.M j := h.readC ok (m_lt hj)

theorem readM0 (ok : J.Ok) (h : J.Mem G T μ) (hN : 0 < J.N) :
    μ (J.env.addr «c» J.rm) = J.M 0 := by
  have := h.readM ok hN
  rwa [add_ofNat_zero] at this

theorem readRR (ok : J.Ok) (h : J.Mem G T μ) {j : Nat} (hj : j < J.N) :
    μ (J.env.addr «c» (J.rr + BitVec.ofNat 32 j)) = J.RR j := by
  show _ = J.mem (J.env.addr «c» (J.rr + BitVec.ofNat 32 j))
  rw [rr_eq]; exact h.readC ok (rr_lt hj)

theorem readF (ok : J.Ok) (h : J.Mem G T μ) {j : Nat} (hj : j < J.N) :
    μ (J.env.addr «c» (J.rf + BitVec.ofNat 32 j)) = J.F j := by
  show _ = J.mem (J.env.addr «c» (J.rf + BitVec.ofNat 32 j))
  rw [rf_eq]; exact h.readC ok (rf_lt hj)

theorem readQ (ok : J.Ok) (h : J.Mem G T μ) {j : Nat} (hj : j < J.N) :
    μ (J.env.addr «c» (J.rq + BitVec.ofNat 32 j)) = J.Q j := by
  show _ = J.mem (J.env.addr «c» (J.rq + BitVec.ofNat 32 j))
  rw [rq_eq]; exact h.readC ok (rq_lt (by omega))

theorem readT0 (h : J.Mem G T μ) : μ (J.env.addr «s» J.sT) = T 0 := by
  have := h.acc 0 (Nat.zero_le _)
  rwa [add_ofNat_zero] at this

/-- A store to scratch word `i` of the thread, in terms of what it does
    to the slots and the accumulator. -/
private theorem store (ok : J.Ok) (h : J.Mem G T μ) {i : Nat} (hi : i < J.SL) (x : U32)
    {G' : Slot → Limbs} {T' : Limbs}
    (hG : ∀ r j, j < J.N → G' r j = if J.pos r + j = i then x else G r j)
    (hT : ∀ j, j ≤ J.N → T' j = if J.N + J.N + J.N + J.N + j = i then x else T j) :
    J.Mem G' T' (update μ (J.env.addr «s» (J.sx + BitVec.ofNat 32 i)) x) := by
  have hne : ∀ {k}, k < J.SL → k ≠ i → J.env.addr «s» (J.sx + BitVec.ofNat 32 k) ≠
      J.env.addr «s» (J.sx + BitVec.ofNat 32 i) :=
    fun hk hki e => hki (ok.spanS.inj ok.valid (by decide) hk hi e)
  refine ⟨fun y hy => ?_, fun r j hj => ?_, fun j hj => ?_⟩
  · rw [update_other _ _ _ _ (fun e => hy ⟨i, hi, e⟩)]; exact h.frame y hy
  · rw [hG r j hj, off_eq]
    split
    · rename_i e; rw [e, update_same]
    · rename_i e; rw [update_other _ _ _ _ (hne (pos_lt r hj) e), ← off_eq]; exact h.slot r j hj
  · rw [hT j hj, sT_eq]
    split
    · rename_i e; rw [e, update_same]
    · rename_i e; rw [update_other _ _ _ _ (hne (acc_lt hj) e), ← sT_eq]; exact h.acc j hj

/-- A store to accumulator word `j`. -/
theorem storeT (ok : J.Ok) (h : J.Mem G T μ) {j : Nat} (hj : j ≤ J.N) (x : U32) :
    J.Mem G (upd T j x) (update μ (J.env.addr «s» (J.sT + BitVec.ofNat 32 j)) x) := by
  rw [sT_eq]
  refine h.store ok (acc_lt hj) x (fun r k hk => ?_) (fun k hk => ?_)
  · rw [ite_eq_right (pos_ne_acc r hk)]
  · unfold upd
    by_cases e : k = j
    · rw [ite_eq_left e, ite_eq_left (by rw [e])]
    · rw [ite_eq_right e, ite_eq_right (by omega)]

/-- A store to limb `j` of slot `r`. -/
theorem storeG (ok : J.Ok) (h : J.Mem G T μ) (r : Slot) {j : Nat} (hj : j < J.N) (x : U32) :
    J.Mem (put G r (upd (G r) j x)) T
      (update μ (J.env.addr «s» (J.off r + BitVec.ofNat 32 j)) x) := by
  rw [off_eq]
  refine h.store ok (pos_lt r hj) x (fun r' k hk => ?_) (fun k hk => ?_)
  · unfold put upd
    by_cases e : J.pos r' + k = J.pos r + j
    · obtain ⟨rfl, rfl⟩ := pos_inj hk hj e
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e]
      by_cases e' : r' = r
      · subst e'
        rw [ite_eq_left rfl, ite_eq_right (fun e'' => e (by rw [e'']))]
      · rw [ite_eq_right e']
  · rw [ite_eq_right (fun e => pos_ne_acc r hj e.symm)]

/-- A store to limb `j` of a slot whose contents are being replaced. -/
theorem storeD (ok : J.Ok) {r : Slot} {D : Limbs} (h : J.Mem (put G r D) T μ) {j : Nat}
    (hj : j < J.N) (x : U32) :
    J.Mem (put G r (upd D j x)) T
      (update μ (J.env.addr «s» (J.off r + BitVec.ofNat 32 j)) x) := by
  have := h.storeG ok r hj x
  rwa [put_put, put_same] at this

end Mem

/-! ### Variables -/

/-- The variables that keep their value from the set-up to the end. -/
structure Fixed (J : Job) (f : Nat → U32) : Prop where
  htx : f «tx» = J.cx
  hn : f «n» = J.cn
  hzero : f «zero» = 0
  hone : f «one» = 1
  hpo : f «po» = J.rx
  hmo : f «mo» = J.rm
  hro : f «ro» = J.rr
  hfo : f «fo» = J.rf
  hqo : f «qo» = J.rq
  hxo : f «xo» = J.off .X
  hyo : f «yo» = J.off .Y
  hno : f «no» = J.off .Z
  hao : f «ao» = J.off .A
  hto : f «to» = J.sT
  htn : f «tn» = J.sT + BitVec.ofNat 32 J.N
  hte : f «te» = J.sT + BitVec.ofNat 32 (J.N + 1)
  hmp : f «mp» = J.cmp
  hkk : f «kk» = J.ck

/-- `Fixed` looks only at variables up to `te`, and at `mp` and `kk`. -/
theorem Fixed.congr {f f' : Nat → U32} (h : ∀ j, j < 22 ∨ j = 25 ∨ j = 26 → f' j = f j)
    (hF : J.Fixed f) : J.Fixed f' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [h _ (by decide)]; assumption)

/-- Assigning any other variable keeps the fixed ones. -/
theorem fixed_update {f : Nat → U32} {j : Nat} (hj : 22 ≤ j) (hj' : j ≠ 25) (hj'' : j ≠ 26)
    (x : U32) : J.Fixed (update f j x) ↔ J.Fixed f :=
  ⟨Fixed.congr (fun i hi => (update_other _ _ _ _ (by omega)).symm),
   Fixed.congr (fun i hi => update_other _ _ _ _ (by omega))⟩

/-- The variables one multiplication of the main loop keeps: the fixed
    ones, the iteration counter `o` and the bounds `ops`, `bend`, `bm1`,
    the selected slots `q.pa`, `q.pb`, `q.pd`, the scanner `q.sc`, and the
    status `st = 0` (still running). -/
structure Vars (J : Job) (vo vops vbend vbm1 : U32) (q : Sel) (f : Nat → U32) : Prop where
  fixed : J.Fixed f
  ho : f «o» = vo
  hops : f «ops» = vops
  hbend : f «bend» = vbend
  hbm1 : f «bm1» = vbm1
  hpa : f «pa» = J.off q.pa
  hpb : f «pb» = J.off q.pb
  hpd : f «pd» = J.off q.pd
  hwi : f «wi» = q.sc.wi
  hnb : f «nb» = q.sc.nb
  hew : f «ew» = q.sc.ew
  htop : f «top» = q.sc.top
  hst : f «st» = 0

/-- `Vars` looks only at variables up to `top`, and at `st` and `o`. -/
theorem Vars.congr {vo vops vbend vbm1 : U32} {q : Sel} {f f' : Nat → U32}
    (h : ∀ j, j < 34 ∨ j = 36 ∨ j = 43 → f' j = f j) (hV : J.Vars vo vops vbend vbm1 q f) :
    J.Vars vo vops vbend vbm1 q f' := by
  obtain ⟨hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hV
  refine ⟨hF.congr (fun j hj => h j (by omega)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [h _ (by decide)]; assumption)

/-- Assigning a temporary or an inner loop variable keeps them. -/
theorem vars_update {vo vops vbend vbm1 : U32} {q : Sel} {f : Nat → U32} {j : Nat}
    (hj : 37 ≤ j) (hj' : j ≠ 43) (x : U32) :
    J.Vars vo vops vbend vbm1 q (update f j x) ↔ J.Vars vo vops vbend vbm1 q f :=
  ⟨Vars.congr (fun i hi => (update_other _ _ _ _ (by omega)).symm),
   Vars.congr (fun i hi => update_other _ _ _ _ (by omega))⟩

end Job

theorem cmp_ge_true {n : Nat} (a b : BitVec n) : (Cmp.eval .ge a b = true) = (b ≤ a) := by
  simp [Cmp.eval, BitVec.le_def]
theorem cmp_ge_false {n : Nat} (a b : BitVec n) : (Cmp.eval .ge a b = false) = (¬ b ≤ a) := by
  simp [Cmp.eval, BitVec.le_def]

/-- Symbolic execution of loop-free code: unfold `wp`, evaluate operands
    and comparisons, and resolve every variable lookup. -/
macro "mrstep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [wp, wpPre, Opd.eval_var32, Opd.eval_var64, Opd.eval_lit, State.set32_v32,
    State.set32_v64, State.set64_v32, State.set64_v64, State.set_mem, BinOp.eval, ShiftOp.eval,
    toNat_1, toNat_31, toNat_32, toNat_63, var_update, «v», «p», «c», «s», «tx», «ty», «n»,
    «pairs», «zero», «one», «pl», «po», «ci», «rl», «sl», «mo», «ro», «fo», «qo», «xo», «yo»,
    «no», «ao», «to», «tn», «te», «pa», «pb», «pd», «mp», «kk», «ops», «bend», «bm1», «wi»,
    «nb», «ew», «top», «act», «par», «st», «e1», «e2», «ix», «w», «u», «j0», «o», «j1», «i»,
    «j2», «j3», «j4», «j5», «j6», «bw», «uw», «pr», «t», «cy», «th», «br», Nat.reduceEqDiff,
    Nat.reduceLeDiff, ↓reduceIte, ne_eq, not_false_eq_true, Job.fixed_update, Job.vars_update,
    ofNat_succ, loop_zero, loop_succ, Nat.zero_add, true_and, and_true, cmp_lt_true,
    cmp_lt_false, cmp_eq_true, cmp_eq_false, cmp_ne_true, cmp_ne_false, cmp_ge_true,
    cmp_ge_false, $ts,*])

end Kern.MillerRabin
