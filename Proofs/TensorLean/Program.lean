import Proofs.TensorLean.ProgramSim
import Proofs.PtxProof.Go

set_option autoImplicit false

namespace TensorProgram
open PtxSem.Semantics

variable {𝕜 : Type}

/-- Disjoint 128-byte input allocations starting at 64 and 192, followed by
132 writable bytes starting at 320 (including the carry word for width 32). -/
def baseAddr : PtxProof.Param → Nat
  | .x => 64
  | .y => 192
  | .z => 320

def capacity : PtxProof.Param → Nat
  | .x | .y => 32
  | .z => 33

def params (q : PtxProof.Param) : PtxProof.Address := BitVec.ofNat 64 (baseAddr q)

def allocAddr (i : Nat) : Nat := 64 + 4*i

def Footprint (a : Nat) : Prop := ∃ i, i < 97 ∧ a = allocAddr i

private theorem ptr_nat (q : PtxProof.Param) : (params q).toNat = baseAddr q := by
  cases q <;> rfl

theorem limb_nat (q : PtxProof.Param) (i : Nat) (hi : i < capacity q) :
    (PtxProof.limbAddr (params q) i).toNat = baseAddr q + 4*i := by
  have h : baseAddr q + 4*i < 2^64 := by cases q <;> simp [baseAddr, capacity] at * <;> omega
  have ho : 4*i < 2^64 := by omega
  simp only [PtxProof.limbAddr, PtxProof.addr, BitVec.toNat_add, BitVec.toNat_ofNat, ptr_nat,
    Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt h]

private theorem limb_safe (q : PtxProof.Param) (i : Nat) (hi : i < capacity q) :
    let a := (PtxProof.limbAddr (params q) i).toNat
    a % 4 = 0 ∧ Footprint a := by
  dsimp only
  rw [limb_nat q i hi]
  cases q with
  | x =>
    change (64 + 4*i) % 4 = 0 ∧ Footprint (64 + 4*i)
    exact ⟨by omega, i, by change i < 32 at hi; omega, rfl⟩
  | y =>
    change (192 + 4*i) % 4 = 0 ∧ Footprint (192 + 4*i)
    exact ⟨by omega, 32+i, by change i < 32 at hi; omega, by unfold allocAddr; omega⟩
  | z =>
    change (320 + 4*i) % 4 = 0 ∧ Footprint (320 + 4*i)
    exact ⟨by omega, 64+i, by change i < 33 at hi; omega, by unfold allocAddr; omega⟩

theorem validLayout (n : Nat) (hn : n ≤ 32) : PtxProof.ValidLayout params n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q; cases q <;> decide
  · change 64 + 4*n ≤ 2^64; omega
  · change 192 + 4*n ≤ 2^64; omega
  · change 320 + 4*(n+1) ≤ 2^64; omega
  · intro i j hi hj he
    have eq := congrArg BitVec.toNat he
    rw [limb_nat .x i (by change i < 32; omega), limb_nat .z j (by change j < 33; omega)] at eq
    change 64 + 4*i = 320 + 4*j at eq
    omega
  · intro i j hi hj he
    have eq := congrArg BitVec.toNat he
    rw [limb_nat .y i (by change i < 32; omega), limb_nat .z j (by change j < 33; omega)] at eq
    change 192 + 4*i = 320 + 4*j at eq
    omega

/-- Input words fill their respective subranges; output words are initialized to zero. -/
def inputImage (x y : PtxProof.Limbs) (a : PtxProof.Address) : PtxProof.Word :=
  if a.toNat < 192 then x ((a.toNat - 64) / 4)
  else if a.toNat < 320 then y ((a.toNat - 192) / 4)
  else 0

def refInitial (x y : PtxProof.Limbs) : PtxProof.State :=
  ⟨fun _ => 0, fun _ => 0, 0, inputImage x y, false⟩

theorem refInitialized (x y : PtxProof.Limbs) (n : Nat) (hn : n ≤ 32) :
    PtxProof.Initialized params n (refInitial x y) x y := by
  constructor <;> intro i hi
  · change inputImage x y (PtxProof.limbAddr (params .x) i) = x i
    unfold inputImage
    rw [limb_nat .x i (by change i < 32; omega)]
    change (if 64 + 4*i < 192 then x ((64 + 4*i - 64) / 4) else _) = _
    rw [ite_eq_left (by omega), show (64 + 4*i - 64) / 4 = i by omega]
  · change inputImage x y (PtxProof.limbAddr (params .y) i) = y i
    unfold inputImage
    rw [limb_nat .y i (by change i < 32; omega)]
    change (if 192 + 4*i < 192 then _ else if 192 + 4*i < 320 then
      y ((192 + 4*i - 192) / 4) else _) = _
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (192 + 4*i - 192) / 4 = i by omega]

private def fill (get : Nat → PtxProof.Word) : Nat → Mem 𝕜
  | 0 => Mem.empty
  | k+1 => (fill get k).wr (allocAddr k) (some (wordCell (get k)))

private theorem fill_grid (get : Nat → PtxProof.Word) (k : Nat) :
    WordGrid (fill (𝕜 := 𝕜) get k) := by
  induction k with
  | zero => exact grid_empty
  | succ k ih => exact grid_wr _ ih _ (by unfold allocAddr; omega) _

private theorem fill_read (get : Nat → PtxProof.Word) (k i : Nat) (hi : i < k) :
    (fill (𝕜 := 𝕜) get k).rd (allocAddr i) = some (wordCell (get i)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change ((fill get k : Mem 𝕜).wr _ _).rd _ = _
    by_cases eq : i = k
    · subst i
      exact Mem.rd_wr_eq _ _ _
    · rw [Mem.rd_wr_ne _ _ (show allocAddr k ≠ allocAddr i by unfold allocAddr; omega)]
      exact ih (by omega)

def initialThread : Thread 𝕜 where
  pc := 0
  status := .running
  regs := ⟨fun _ => false, fun _ => .int 0, fun _ => .int 0, fun _ => .int 0,
    fun _ => .int 0, fun _ => .int 0⟩

def initialShared (x y : PtxProof.Limbs) : CTAShared 𝕜 where
  shared := Mem.empty
  mbar := fun _ => none
  global := fill (fun i => inputImage x y (BitVec.ofNat 64 (allocAddr i))) 97

private theorem initialMatches (x y : PtxProof.Limbs) :
    Matches Footprint (refInitial x y) (initialThread (𝕜 := 𝕜)) (initialShared x y) := by
  refine ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, fill_grid _ _, ?_⟩
  intro a ⟨i, hi, ha⟩
  have he : BitVec.ofNat 64 (allocAddr i) = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← ha, Nat.mod_eq_of_lt a.isLt]
  change (fill _ 97 : Mem 𝕜).rd a.toNat = _
  rw [ha, fill_read _ _ _ hi, he]
  rfl

private def Ready (s : PtxProof.State) : Prop :=
  s.halted = false ∧ s.ptr .px = params .x ∧ s.ptr .py = params .y ∧ s.ptr .pz = params .z

private theorem prologue_safe (s : PtxProof.State) (hs : s.halted = false) :
    SafeCode params Footprint s PtxProof.prologue ∧ Ready (PtxProof.run params s PtxProof.prologue) := by
  constructor
  · simp [SafeCode, PtxProof.prologue, PtxProof.step, PtxProof.stepActive, hs, InFootprint]
  · simp [Ready, PtxProof.run, PtxProof.prologue, PtxProof.step, PtxProof.stepActive, hs, PtxProof.update]

private theorem limb_safeCode (s : PtxProof.State) (i : Nat) (hi : i < 32) (hs : Ready s) :
    SafeCode params Footprint s (PtxProof.limbCode i) ∧ Ready (PtxProof.run params s (PtxProof.limbCode i)) := by
  obtain ⟨alive, px, py, pz⟩ := hs
  have hx := limb_safe .x i hi
  have hy := limb_safe .y i hi
  have hz := limb_safe .z i (show i < capacity .z by change i < 33; omega)
  constructor
  · simpa [SafeCode, PtxProof.limbCode, PtxProof.step, PtxProof.stepActive, alive, InFootprint,
      px, py, pz, PtxProof.limbAddr] using And.intro hx (And.intro hy hz)
  · simp [Ready, PtxProof.run, PtxProof.limbCode, PtxProof.step, PtxProof.stepActive, alive, px, py, pz]

private theorem body_safe (s : PtxProof.State) (k : Nat) (hk : k ≤ 32) (hs : Ready s) :
    SafeCode params Footprint s (PtxProof.body k) ∧ Ready (PtxProof.run params s (PtxProof.body k)) := by
  induction k with
  | zero => exact ⟨trivial, hs⟩
  | succ k ih =>
    obtain ⟨safe, ready⟩ := ih (by omega)
    obtain ⟨safe', ready'⟩ := limb_safeCode _ k (by omega) ready
    rw [PtxProof.body, PtxProof.run_append]
    exact ⟨safe_append _ _ _ _ _ safe safe', ready'⟩

private theorem epilogue_safe (s : PtxProof.State) (n : Nat) (hn : n ≤ 32) (hs : Ready s) :
    SafeCode params Footprint s (PtxProof.epilogue n) := by
  obtain ⟨alive, _, _, pz⟩ := hs
  have h := limb_safe .z n (show n < capacity .z by change n < 33; omega)
  simpa [SafeCode, PtxProof.epilogue, PtxProof.step, PtxProof.stepActive, alive, InFootprint,
    pz, PtxProof.limbAddr] using h

theorem canonicalSafe (x y : PtxProof.Limbs) (n : Nat) (hn : n ≤ 32) :
    SafeCode params Footprint (refInitial x y) (PtxProof.lower n) := by
  obtain ⟨safeP, afterP⟩ := prologue_safe (refInitial x y) rfl
  obtain ⟨safeB, afterB⟩ := body_safe _ n hn afterP
  apply safe_append _ _ _ _ _ (safe_append _ _ _ _ _ safeP safeB)
  rw [PtxProof.run_append]
  exact epilogue_safe _ n hn afterB

/-- Observable from the original load API: absence or noninteger content fails decoding. -/
def readWord (m : Mem 𝕜) (a : Nat) : Option PtxProof.Word :=
  (m.intAt? a .w32).map (fun z => BitVec.ofNat 32 z.toNat)

def readOutput (m : Mem 𝕜) : Nat → Option (List PtxProof.Word)
  | 0 => some []
  | k+1 => do
    let ws ← readOutput m k
    let w ← readWord m (baseAddr .z + 4*k)
    pure (ws ++ [w])

private theorem readWord_cell (m : Mem 𝕜) (a : Nat) (w : PtxProof.Word)
    (h : m.rd a = some (wordCell w)) : readWord m a = some w := by
  have hl := load_cell m a _ h
  change m.load a .w32 = some (.int (w.toNat : ℤ)) at hl
  simp [readWord, MemRead.intAt?, hl]

private theorem readOutput_match {s : PtxProof.State} {t : Thread 𝕜} {sh : CTAShared 𝕜}
    (h : Matches Footprint s t sh) (k : Nat) (hk : k ≤ 33) :
    readOutput sh.global k = some (PtxProof.readWords s.mem (params .z) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hc : k < capacity .z := by change k < 33; omega
    have hm := readWord_cell _ _ _ (h.memory _ (limb_safe .z k hc).2)
    rw [limb_nat .z k hc] at hm
    rw [readOutput, ih (by omega), hm]
    rfl

section Endpoint
variable [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- All supported canonical widths: the translated actual Go lowering executes with
no failed steps, exits, and writes the Go-returned words and its zero-extended carry.
The same memory observation, decoded least-significant word first, is the exact sum. -/
theorem canonical_exec (n : Nat) (positive : 1 ≤ n) (bounded : n ≤ 32) (x y : PtxProof.Limbs) :
    ∃ t sh,
      Fetched (launch params) ((PtxProof.Go.lower (PtxProof.Go.canonical n)).map translate)
        (initialThread (𝕜 := 𝕜)) (initialShared x y) t sh ∧
      t.status = .exited ∧
      readOutput sh.global (n+1) = some ((PtxProof.Go.exec (PtxProof.Go.canonical n) x y).1 ++
        [(PtxProof.Go.exec (PtxProof.Go.canonical n) x y).2]) ∧
      (readOutput sh.global (n+1)).map PtxProof.decode =
        some (PtxProof.inputValue x n + PtxProof.inputValue y n) := by
  rw [PtxProof.Go.lower_canonical, PtxProof.Go.exec_eq_ripple]
  have layout := validLayout n bounded
  have input := refInitialized x y n bounded
  have alive : (refInitial x y).halted = false := rfl
  have final := PtxProof.lowering_preserves_source positive bounded layout alive input
  have words := PtxProof.lowering_output_buffer positive bounded layout alive input
  have sum := PtxProof.lowering_packed_value positive bounded layout alive
  rw [← PtxProof.inputValue_eq_decode input.1, ← PtxProof.inputValue_eq_decode input.2] at sum
  obtain ⟨t, sh, run, hm⟩ := simulate_code (𝕜 := 𝕜) params Footprint _ _ _ (PtxProof.lower n)
    (initialMatches x y) (canonicalSafe x y n bounded)
  have out := readOutput_match hm (n+1) (by omega)
  have exit : t.status = .exited := by simpa [final.1] using hm.status
  have fetch := run.fetched exit [] rfl
  exact ⟨t, sh, fetch, exit, out.trans (congrArg some words),
    by rw [out, Option.map_some, sum]⟩

end Endpoint

#print axioms canonical_exec

end TensorProgram
