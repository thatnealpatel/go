import Proofs.TensorLean.Encoding
import Proofs.TensorLean.PtxBridge

set_option autoImplicit false

namespace TensorProgram
open PtxSem.Semantics

variable {𝕜 : Type}

def wordCell (w : PtxProof.Word) : Cell 𝕜 := ⟨.w32, .int (w.toNat : ℤ)⟩
def ptrCell (p : PtxProof.Address) : Cell 𝕜 := ⟨.w64, .int (p.toNat : ℤ)⟩

def launch (p : PtxProof.Params) : Launch 𝕜 where
  param := ((((Mem.empty : Mem 𝕜).wr 0 (some (ptrCell (p .x)))).wr
    8 (some (ptrCell (p .y)))).wr 16 (some (ptrCell (p .z))))
  paramBytes := 24
  ntid := some ⟨1, 1, 1⟩

theorem load_cell (m : Mem 𝕜) (a : Nat) (c : Cell 𝕜) (h : m.rd a = some c) :
    m.load a c.w = some c.v := by
  simp [MemRead.load, MemRead.cellAt?, h]

theorem paramCell (p : PtxProof.Params) (q : PtxProof.Param) :
    (launch (𝕜 := 𝕜) p).param.rd (paramOffset q) = some (ptrCell (p q)) := by
  cases q <;> simp [launch, paramOffset, Mem.rd_wr_eq, Mem.rd_wr_ne]

/-- The global allocation contains only aligned u32 cells. In particular it contains no
64-bit pair cell for `Mem.splitPair` to rewrite. -/
def WordGrid (m : Mem 𝕜) : Prop :=
  ∀ a c, m.rd a = some c → a % 4 = 0 ∧ c.w = .w32

theorem grid_empty : WordGrid (Mem.empty : Mem 𝕜) := by
  intro a c h
  simp [Mem.rd_empty] at h

theorem grid_wr (m : Mem 𝕜) (h : WordGrid m) (a : Nat) (ha : a % 4 = 0)
    (v : PtxProof.Word) : WordGrid (m.wr a (some (wordCell v))) := by
  intro b c hc
  rcases eq_or_ne a b with rfl | hne
  · rw [Mem.rd_wr_eq, Option.some.injEq] at hc
    exact ⟨ha, hc ▸ rfl⟩
  · rw [Mem.rd_wr_ne _ _ hne] at hc
    exact h b c hc

private theorem splitPair_grid (m : Mem 𝕜) (h : WordGrid m) (a : Nat) :
    m.splitPair a .w32 = m := by
  unfold Mem.splitPair
  change (match m.rd (a - a % 8) with
    | some ⟨w, .pair lo hi⟩ =>
      if w = .w64 then (m.wr (a - a % 8) (some ⟨.w32, lo⟩)).wr
        (a - a % 8 + 4) (some ⟨.w32, hi⟩) else m
    | _ => m) = m
  cases hr : m.rd (a - a % 8) with
  | none => rfl
  | some c =>
    obtain ⟨w, v⟩ := c
    obtain ⟨_, hw⟩ := h _ _ hr
    change w = .w32 at hw
    subst w
    cases v <;> rfl

private def clearWordAt (a : Nat) (m : Mem 𝕜) (k : Nat) : Mem 𝕜 :=
  let y := a + k - 7
  match m.rd y with
  | some c => if Mem.overlaps y c.w a 4 then m.wr y none else m
  | none => m

private theorem clearWordAt_frame (a b k : Nat) (m : Mem 𝕜)
    (h : ∀ c, m.rd b = some c → Mem.overlaps b c.w a 4 = false) :
    (clearWordAt a m k).rd b = m.rd b := by
  unfold clearWordAt
  dsimp only
  split
  next c hc =>
    split
    next hov =>
      by_cases hne : a + k - 7 = b
      · rw [hne] at hc hov
        simp [h _ hc] at hov
      · exact Mem.rd_wr_ne _ _ hne
    next => rfl
  next => rfl

private theorem clearWord_frame (a b : Nat) (m : Mem 𝕜)
    (h : ∀ c, m.rd b = some c → Mem.overlaps b c.w a 4 = false) :
    (m.clear a 4).rd b = m.rd b := by
  change ((List.range (4 + 7)).foldl (clearWordAt a) m).rd b = m.rd b
  generalize List.range (4 + 7) = ks
  induction ks generalizing m with
  | nil => rfl
  | cons k ks ih =>
    have hf := clearWordAt_frame a b k m h
    rw [List.foldl_cons, ih, hf]
    intro c hc
    rw [hf] at hc
    exact h c hc

/-- Read-after-write facts for the original `Mem.store`, including its clear pass. -/
theorem rd_store_same (m : Mem 𝕜) (a : Nat) (v : PtxProof.Word) :
    (m.store a .w32 (.int (v.toNat : ℤ))).rd a = some (wordCell v) := by
  exact Mem.rd_wr_eq _ _ _

/-- Distinct aligned words occupy disjoint byte ranges; `clear` preserves their reads. -/
theorem rd_store_other (m : Mem 𝕜) (h : WordGrid m) {a b : Nat}
    (ha : a % 4 = 0) (hne : a ≠ b) (v : PtxProof.Word) :
    (m.store a .w32 (.int (v.toNat : ℤ))).rd b = m.rd b := by
  unfold Mem.store
  rw [splitPair_grid m h, Mem.rd_wr_ne _ _ hne]
  apply clearWord_frame
  intro c hc
  obtain ⟨hb, hw⟩ := h b c hc
  simp only [Mem.overlaps, hw, Width.bytes, decide_eq_false_iff_not]
  have hqa := Nat.mod_add_div a 4
  have hqb := Nat.mod_add_div b 4
  rw [ha, Nat.zero_add] at hqa
  rw [hb, Nat.zero_add] at hqb
  have hne' : a / 4 ≠ b / 4 := fun he => hne (by rw [← hqa, ← hqb, he])
  intro ⟨hab, hba⟩
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have h := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ, hqa, hqb] at h
    exact (Nat.not_lt.mpr h) hab
  · have h := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_succ, hqa, hqb] at h
    exact (Nat.not_lt.mpr h) hba

theorem grid_store (m : Mem 𝕜) (h : WordGrid m) (a : Nat) (ha : a % 4 = 0)
    (v : PtxProof.Word) : WordGrid (m.store a .w32 (.int (v.toNat : ℤ))) := by
  intro b c hc
  rcases eq_or_ne a b with rfl | hne
  · rw [rd_store_same, Option.some.injEq] at hc
    exact ⟨ha, hc ▸ rfl⟩
  · rw [rd_store_other m h ha hne v] at hc
    exact h b c hc

section Step
variable [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Real parameter load, starting at the actual ABI offset in the initialized launch. -/
theorem step_param (p : PtxProof.Params) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (dst : PtxProof.Ptr) (src : PtxProof.Param) :
    exec (launch p) 0 (translate (.ldParam dst src)) th sh =
      .next (th.set (ptrReg dst) (.int ((p src).toNat : ℤ))).next sh := by
  have h := load_cell _ _ _ (paramCell (𝕜 := 𝕜) p src)
  change (launch (𝕜 := 𝕜) p).param.load (paramOffset src) .w64 =
    some (.int ((p src).toNat : ℤ)) at h
  cases src <;>
    simp [translate, exec, Thread.addrIn?, Thread.addr?, paramOffset, Width.bits, Width.bytes,
      Launch.placeOf, Launch.spaceAt, Launch.read, withSome, ITy.widen] at h ⊢ <;> rw [h]

omit [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- The device addressing rule agrees with the compiler's wrapped u64 address.
Bounds used in the canonical proof rule out wrapping in either semantics. -/
theorem addr_global (th : Thread 𝕜) (base : PtxProof.Ptr) (off : Nat) (p : PtxProof.Address)
    (hp : th.regs.get (ptrReg base) = .int (p.toNat : ℤ)) :
    th.addrIn? .global (.reg (ptrReg base) (off : ℤ)) = some (PtxProof.addr p off).toNat := by
  simp [Thread.addrIn?, Thread.addr?, Thread.int?, Thread.eval, hp, Width.bits, PtxProof.addr,
    BitVec.toNat_add]
  rw [← Int.natCast_add]
  change (((p.toNat + off : Nat) : ℤ) % ((2^64 : Nat) : ℤ)).toNat = _
  rw [← Int.natCast_emod, Int.toNat_natCast]
  rfl

theorem step_load (p : PtxProof.Params) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (dst : PtxProof.Reg) (base : PtxProof.Ptr) (off a : Nat) (v : PtxProof.Word)
    (ha : th.addrIn? .global (.reg (ptrReg base) (off : ℤ)) = some a)
    (halign : a % 4 = 0) (hv : sh.global.rd a = some (wordCell v)) :
    exec (launch p) 0 (translate (.ldGlobal dst base off)) th sh =
      .next (th.set (wordReg dst) (.int (v.toNat : ℤ))).next sh := by
  have hld := load_cell _ _ _ hv
  change sh.global.load a .w32 = some (.int (v.toNat : ℤ)) at hld
  simp [translate, exec, ha, halign, Width.bytes,
    Launch.placeOf, Launch.spaceAt, Launch.read, withSome, ITy.widen, hld]

theorem step_store (p : PtxProof.Params) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (base : PtxProof.Ptr) (off a : Nat) (src : PtxProof.Reg) (v : PtxProof.Word)
    (ha : th.addrIn? .global (.reg (ptrReg base) (off : ℤ)) = some a)
    (halign : a % 4 = 0) (hv : th.regs.get (wordReg src) = .int (v.toNat : ℤ)) :
    exec (launch p) 0 (translate (.stGlobal base off src)) th sh =
      .next th.next { sh with global := sh.global.store a .w32 (.int (v.toNat : ℤ)) } := by
  have chop : Val.chop .w32 .w32 (.int (v.toNat : ℤ) : Val 𝕜) =
      some (.int (v.toNat : ℤ)) := rfl
  simp [translate, exec, ha, halign, Width.bytes, Thread.eval, hv,
    Launch.placeOf, Launch.spaceAt, withSome, chop, CTAShared.write]

end Step
end TensorProgram
