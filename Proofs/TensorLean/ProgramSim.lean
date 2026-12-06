import Proofs.TensorLean.ProgramMemory

set_option autoImplicit false

namespace TensorProgram
open PtxSem.Semantics

variable {𝕜 : Type}

section Runs
variable [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- A per-thread run that explicitly fetches each instruction at the real thread PC.
The only transitions are successful applications of upstream `exec`. -/
inductive Fetched (L : Launch 𝕜) (code : List Instr) :
    Thread 𝕜 → CTAShared 𝕜 → Thread 𝕜 → CTAShared 𝕜 → Prop where
  | halt {t sh} (exited : t.status = .exited) : Fetched L code t sh t sh
  | step {i t sh u sh' v sh''} (alive : t.status = .running)
      (fetch : code[t.pc]? = some i) (next : exec L 0 i t sh = .next u sh')
      (rest : Fetched L code u sh' v sh'') : Fetched L code t sh v sh''

/-- Compositional sequential traces. Unless the thread has exited, the next step
starts at the very next instruction. -/
inductive Runs (L : Launch 𝕜) :
    List Instr → Thread 𝕜 → CTAShared 𝕜 → Thread 𝕜 → CTAShared 𝕜 → Prop where
  | nil (t sh) : Runs L [] t sh t sh
  | cons {i is t sh u sh' v sh''} (alive : t.status = .running)
      (step : exec L 0 i t sh = .next u sh')
      (pc : u.pc = t.pc + 1 ∨ u.status = .exited)
      (remaining : Runs L is u sh' v sh'') : Runs L (i :: is) t sh v sh''

namespace Runs

theorem append {L : Launch 𝕜} {l r : List Instr} {t u v : Thread 𝕜}
    {m m' m'' : CTAShared 𝕜} (hl : Runs L l t m u m') (hr : Runs L r u m' v m'') :
    Runs L (l ++ r) t m v m'' := by
  induction hl with
  | nil => exact hr
  | cons alive step pc _ ih => exact .cons alive step pc (ih hr)

private theorem stopped {L : Launch 𝕜} {code : List Instr} {t v : Thread 𝕜}
    {sh sh' : CTAShared 𝕜} (h : Runs L code t sh v sh') (exit : t.status = .exited) :
    v = t ∧ sh' = sh := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons alive _ _ _ => simp [exit] at alive

/-- Reassemble a compositional trace into real PC-indexed fetches from the same code. -/
theorem fetched {L : Launch 𝕜} {code : List Instr} {t v : Thread 𝕜}
    {sh sh' : CTAShared 𝕜} (h : Runs L code t sh v sh') (exit : v.status = .exited)
    (pref : List Instr) (hpc : t.pc = pref.length) : Fetched L (pref ++ code) t sh v sh' := by
  induction h generalizing pref with
  | nil => exact .halt exit
  | @cons i tail t sh u su v sv alive step pc hrest ih =>
    have hfetch : (pref ++ i :: tail)[t.pc]? = some i := by
      rw [hpc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    refine .step alive hfetch step ?_
    rcases pc with adv | done
    · have nextPc : u.pc = (pref ++ [i]).length := by simp [adv, hpc]
      simpa [List.append_assoc] using ih exit (pref ++ [i]) nextPc
    · obtain ⟨rfl, rfl⟩ := hrest.stopped done
      exact .halt done

end Runs
end Runs

/-- The reference state and real machine agree on typed registers, carry, exit status,
and all u32 cells in the footprint. Device cells outside it are not observed. -/
structure Matches (footprint : Nat → Prop) (s : PtxProof.State) (t : Thread 𝕜)
    (sh : CTAShared 𝕜) : Prop where
  pointers : ∀ q, t.regs.get (ptrReg q) = .int ((s.ptr q).toNat : ℤ)
  words : ∀ j, t.regs.get (wordReg j) = .int ((s.reg j).toNat : ℤ)
  carry : TensorCarry.CarryRelated s.cc t.carry
  status : t.status = if s.halted then .exited else .running
  grid : WordGrid sh.global
  memory : ∀ a : PtxProof.Address, footprint a.toNat →
    sh.global.rd a.toNat = some (wordCell (s.mem a))

/-- The only safety check needed by this fragment: memory addresses must be aligned and
in the initialized footprint. This does not assume anything about upstream step results. -/
def InFootprint (footprint : Nat → Prop) (s : PtxProof.State) : PtxProof.Instr → Prop
  | .ldGlobal _ base off | .stGlobal base off _ =>
    let a := (PtxProof.addr (s.ptr base) off).toNat
    a % 4 = 0 ∧ footprint a
  | _ => True

private theorem ptr_set_ptr (t : Thread 𝕜) (d j : PtxProof.Ptr) (v : Val 𝕜) :
    (t.set (ptrReg d) v).regs.get (ptrReg j) =
      if j = d then v else t.regs.get (ptrReg j) := by
  cases d <;> cases j <;> simp [Thread.set, ptrReg, RegFile.set, RegFile.get, upd]

private theorem word_set_word (t : Thread 𝕜) (d j : PtxProof.Reg) (v : Val 𝕜) :
    (t.set (wordReg d) v).regs.get (wordReg j) =
      if j = d then v else t.regs.get (wordReg j) := by
  cases d <;> cases j <;> simp [Thread.set, wordReg, RegFile.set, RegFile.get, upd]

private theorem eval_operand {f : Nat → Prop} {s : PtxProof.State} {t : Thread 𝕜}
    {sh : CTAShared 𝕜} (h : Matches f s t sh) (a : PtxProof.Operand) :
    t.eval (operand a) = .int ((PtxProof.readOperand s.reg a).toNat : ℤ) := by
  cases a with
  | reg src => exact h.words src
  | imm w =>
    have hw := w.isLt
    change Val.int ((w.toNat : ℤ) % 2^32) = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rfl

private theorem step_active {p : PtxProof.Params} {s : PtxProof.State} {i : PtxProof.Instr}
    (h : s.halted = false) : PtxProof.step p s i = PtxProof.stepActive p s i := by
  simp [PtxProof.step, h]

variable [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- All five instruction constructors refine the actual `PtxProof.step`. -/
theorem simulate_step (p : PtxProof.Params) (f : Nat → Prop) (s : PtxProof.State)
    (t : Thread 𝕜) (sh : CTAShared 𝕜) (i : PtxProof.Instr) (h : Matches f s t sh)
    (alive : s.halted = false) (safe : InFootprint f s i) :
    ∃ u sh', Runs (launch p) [translate i] t sh u sh' ∧
      Matches f (PtxProof.step p s i) u sh' := by
  have running : t.status = .running := by simpa [alive] using h.status
  rw [step_active alive]
  cases i with
  | ldParam dst src =>
    refine ⟨_, _, .cons running (step_param p t sh dst src) (Or.inl rfl) (.nil _ _), ?_⟩
    refine ⟨?_, h.words, h.carry, h.status, h.grid, h.memory⟩
    intro q
    change (t.set (ptrReg dst) (.int ((p src).toNat : ℤ))).regs.get (ptrReg q) = _
    rw [ptr_set_ptr, h.pointers]
    by_cases he : q = dst <;> simp [PtxProof.stepActive, PtxProof.update, he]
  | ldGlobal dst base off =>
    let a := PtxProof.addr (s.ptr base) off
    have hld := step_load p t sh dst base off a.toNat (s.mem a)
      (addr_global t base off (s.ptr base) (h.pointers base)) safe.1 (h.memory a safe.2)
    refine ⟨_, _, .cons running hld (Or.inl rfl) (.nil _ _), ?_⟩
    refine ⟨h.pointers, ?_, h.carry, h.status, h.grid, h.memory⟩
    intro j
    change (t.set (wordReg dst) (.int ((s.mem a).toNat : ℤ))).regs.get (wordReg j) = _
    rw [word_set_word, h.words]
    by_cases he : j = dst <;> simp [PtxProof.stepActive, PtxProof.update, he, a]
  | stGlobal base off src =>
    let a := PtxProof.addr (s.ptr base) off
    have hst := step_store p t sh base off a.toNat src (s.reg src)
      (addr_global t base off (s.ptr base) (h.pointers base)) safe.1 (h.words src)
    refine ⟨_, _, .cons running hst (Or.inl rfl) (.nil _ _), ?_⟩
    refine ⟨h.pointers, h.words, h.carry, h.status, grid_store _ h.grid _ safe.1 _, ?_⟩
    intro b hb
    change (sh.global.store a.toNat .w32 (.int ((s.reg src).toNat : ℤ))).rd b.toNat =
      some (wordCell (PtxProof.update s.mem a (s.reg src) b))
    by_cases he : b = a
    · subst b
      rw [rd_store_same, PtxProof.update_same]
    · rw [PtxProof.update_other _ _ _ _ he, rd_store_other _ h.grid safe.1,
        h.memory b hb]
      exact fun hn => he (BitVec.eq_of_toNat_eq hn.symm)
  | add dst a b cin cout =>
    have ha := eval_operand h a
    have hb := eval_operand h b
    obtain ⟨u, hstep, hv, hc, hpc⟩ := TensorCarry.exec_addc_ptxproof (launch p) 0 t sh
      cin cout (wordReg dst) (operand a) (operand b) (PtxProof.readOperand s.reg a)
      (PtxProof.readOperand s.reg b) s.cc ha hb h.carry
    refine ⟨u, sh, .cons running hstep (Or.inl hpc) (.nil _ _), ?_⟩
    -- The exact original successor gives the untouched register bank and status frames.
    rw [TensorCarry.exec_addc_flags_u32 (launch p) 0 t sh cin cout _ _ _ _ _
      (PtxProof.readOperand s.reg a).isLt (PtxProof.readOperand s.reg b).isLt ha hb] at hstep
    injection hstep with hu
    subst u
    refine ⟨h.pointers, ?_, hc, h.status, h.grid, h.memory⟩
    intro j
    by_cases he : j = dst
    · subst j
      simpa [PtxProof.stepActive] using hv
    · change (t.set (wordReg dst) _).regs.get (wordReg j) = _
      rw [word_set_word, ite_eq_right he, h.words]
      simp [PtxProof.stepActive, PtxProof.update, he]
  | ret =>
    refine ⟨{ t with status := .exited }, sh, .cons running rfl (Or.inr rfl) (.nil _ _), ?_⟩
    exact ⟨h.pointers, h.words, h.carry, rfl, h.grid, h.memory⟩

/-- A structural safety certificate over the reference instruction stream. Each obligation
is checked at the particular reference state before the instruction (not an upstream result). -/
def SafeCode (p : PtxProof.Params) (f : Nat → Prop) : PtxProof.State → List PtxProof.Instr → Prop
  | _, [] => True
  | s, i :: is => s.halted = false ∧ InFootprint f s i ∧ SafeCode p f (PtxProof.step p s i) is

theorem safe_append (p : PtxProof.Params) (f : Nat → Prop) (s : PtxProof.State)
    (l r : List PtxProof.Instr) (hl : SafeCode p f s l)
    (hr : SafeCode p f (PtxProof.run p s l) r) : SafeCode p f s (l ++ r) := by
  induction l generalizing s with
  | nil => exact hr
  | cons i is ih => exact ⟨hl.1, hl.2.1, ih _ hl.2.2 hr⟩

theorem simulate_code (p : PtxProof.Params) (f : Nat → Prop) (s : PtxProof.State)
    (t : Thread 𝕜) (sh : CTAShared 𝕜) (code : List PtxProof.Instr) (h : Matches f s t sh)
    (safe : SafeCode p f s code) :
    ∃ u sh', Runs (launch p) (code.map translate) t sh u sh' ∧
      Matches f (PtxProof.run p s code) u sh' := by
  induction code generalizing s t sh with
  | nil => exact ⟨t, sh, .nil _ _, h⟩
  | cons i is ih =>
    obtain ⟨u, sh', hstep, hmatch⟩ := simulate_step p f s t sh i h safe.1 safe.2.1
    obtain ⟨v, sh'', hrest, hfinal⟩ := ih _ _ _ hmatch safe.2.2
    exact ⟨v, sh'', hstep.append hrest, hfinal⟩

end TensorProgram
