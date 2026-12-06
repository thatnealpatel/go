import Std

namespace PtxProof

abbrev Word := BitVec 32
abbrev Carry := BitVec 1
abbrev Address := BitVec 64
abbrev Limbs := Nat → Word
abbrev radix : Nat := 2 ^ 32

/-- Restricted `bits.Add32` contract: a 32-bit unsigned sum and a carry in {0,1}.
    A one-bit input represents exactly the valid values of Go's carry input. -/
def add32 (a b : Word) (cin : Carry) : Word × Carry :=
  let t := a.toNat + b.toNat + cin.toNat
  (BitVec.ofNat 32 t, BitVec.ofNat 1 (t / radix))

/-- Evaluate the low `n` input limbs in least-significant-first order. -/
def ripple (x y : Limbs) : Nat → List Word × Carry
  | 0 => ([], 0)
  | i+1 =>
    let prev := ripple x y i
    let next := add32 (x i) (y i) prev.2
    (prev.1 ++ [next.1], next.2)

inductive Param | x | y | z deriving DecidableEq
inductive Ptr | px | py | pz deriving DecidableEq
inductive Reg | a | b | r deriving DecidableEq
inductive Operand
  | reg (src : Reg)
  | imm (w : Word)
inductive Instr
  | ldParam (dst : Ptr) (src : Param)
  | ldGlobal (dst : Reg) (base : Ptr) (byteOffset : Nat)
  | stGlobal (base : Ptr) (byteOffset : Nat) (src : Reg)
  | add (dst : Reg) (a b : Operand) (readCC writeCC : Bool)
  | ret

/-- Elements are aligned little-endian u32 cells, named by u64 byte address.
    The model is for a single thread and has no faults or concurrent agents. -/
abbrev Memory := Address → Word
abbrev Params := Param → Address

structure State where
  ptr : Ptr → Address
  reg : Reg → Word
  cc : Carry
  mem : Memory
  halted : Bool

def readOperand (regs : Reg → Word) : Operand → Word
  | .reg src => regs src
  | .imm w => w

def addr (p : Address) (offset : Nat) : Address := p + BitVec.ofNat 64 offset

def limbAddr (p : Address) (i : Nat) : Address := addr p (4 * i)

def update [DecidableEq α] (m : α → β) (key : α) (value : β) : α → β :=
  fun k => if k = key then value else m k

@[simp] theorem update_same [DecidableEq α] (m : α → β) (k : α) (v : β) :
    update m k v k = v := ite_eq_left rfl

theorem update_other [DecidableEq α] (m : α → β) (k j : α) (v : β) (h : j ≠ k) :
    update m k v j = m j := ite_eq_right h

/-- Unsigned PTX adder: zero-extend operands into a datapath wide enough to
    include the carry bit. The instruction selects its low word and/or bit 32. -/
def wideAdd (a b : Word) (cc : Carry) : BitVec 33 :=
  a.setWidth 33 + b.setWidth 33 + cc.setWidth 33

def carryBit (v : BitVec 33) : Carry := (v >>> (32 : Nat)).setWidth 1

def stepActive (p : Params) (s : State) : Instr → State
  | .ldParam dst src => {s with ptr := update s.ptr dst (p src)}
  | .ldGlobal dst base offset => {s with reg := update s.reg dst (s.mem (addr (s.ptr base) offset))}
  | .stGlobal base offset src => {s with mem := update s.mem (addr (s.ptr base) offset) (s.reg src)}
  | .add dst a b readCC writeCC =>
    let v := wideAdd (readOperand s.reg a) (readOperand s.reg b) (if readCC then s.cc else 0)
    {s with reg := update s.reg dst (v.setWidth 32), cc := if writeCC then carryBit v else s.cc}
  | .ret => {s with halted := true}

def step (p : Params) (s : State) (ins : Instr) : State :=
  if s.halted then s else stepActive p s ins

def run (p : Params) (s : State) (code : List Instr) : State := code.foldl (step p) s

theorem run_append (p : Params) (s : State) (l r : List Instr) :
    run p s (l ++ r) = run p (run p s l) r := by simp [run]

def prologue : List Instr := [.ldParam .px .x, .ldParam .py .y, .ldParam .pz .z]

def limbCode (i : Nat) : List Instr :=
  [.ldGlobal .a .px (4*i), .ldGlobal .b .py (4*i),
   .add .r (.reg .a) (.reg .b) (i != 0) true, .stGlobal .pz (4*i) .r]

def body : Nat → List Instr
  | 0 => []
  | i+1 => body i ++ limbCode i

def epilogue (n : Nat) : List Instr :=
  [.add .r (.imm 0) (.imm 0) true false, .stGlobal .pz (4*n) .r, .ret]

def lower (n : Nat) : List Instr := (prologue ++ body n) ++ epilogue n

theorem wideAdd_toNat (a b : Word) (c : Carry) :
    (wideAdd a b c).toNat = a.toNat + b.toNat + c.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold wideAdd
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 33),
    BitVec.toNat_setWidth_of_le (by decide : 1 ≤ 33)]
  rw [Nat.mod_eq_of_lt (show a.toNat + b.toNat < 2^33 by omega),
      Nat.mod_eq_of_lt (show a.toNat + b.toNat + c.toNat < 2^33 by omega)]

theorem datapath_agrees (a b : Word) (c : Carry) :
    ((wideAdd a b c).setWidth 32, carryBit (wideAdd a b c)) = add32 a b c := by
  unfold carryBit add32
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, wideAdd_toNat]

private theorem tail_word (c : Carry) : (wideAdd 0 0 c).setWidth 32 = c.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, wideAdd_toNat]

/-- Non-faulting layout for this fragment. Input regions may overlap each
    other if initialization is consistent. No output cell (including the
    saved carry) overlaps either input. All cells start at multiples of four
    and their whole intervals fit in the 64-bit address space. -/
structure ValidLayout (p : Params) (n : Nat) : Prop where
  aligned : ∀ q, (p q).toNat % 4 = 0
  xFits : (p .x).toNat + 4*n ≤ 2^64
  yFits : (p .y).toNat + 4*n ≤ 2^64
  zFits : (p .z).toNat + 4*(n+1) ≤ 2^64
  xSeparate : ∀ i j, i < n → j ≤ n → limbAddr (p .x) i ≠ limbAddr (p .z) j
  ySeparate : ∀ i j, i < n → j ≤ n → limbAddr (p .y) i ≠ limbAddr (p .z) j

def Initialized (p : Params) (n : Nat) (s : State) (x y : Limbs) : Prop :=
  (∀ i, i < n → s.mem (limbAddr (p .x) i) = x i) ∧
  (∀ i, i < n → s.mem (limbAddr (p .y) i) = y i)

def readWords (m : Memory) (p : Address) : Nat → List Word
  | 0 => []
  | i+1 => readWords m p i ++ [m (limbAddr p i)]

private theorem limbAddr_toNat (p : Address) (i : Nat) (h : p.toNat + 4*i < 2^64) :
    (limbAddr p i).toNat = p.toNat + 4*i := by
  have hoff : 4*i < 2^64 := by omega
  simp [limbAddr, addr, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt h]

private theorem zDistinct {p : Params} {n : Nat} (layout : ValidLayout p n)
    {i j : Nat} (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j) :
    limbAddr (p .z) i ≠ limbAddr (p .z) j := by
  have hz := layout.zFits
  intro heq
  have ha := congrArg BitVec.toNat heq
  rw [limbAddr_toNat _ _ (by omega), limbAddr_toNat _ _ (by omega)] at ha
  omega

private theorem readWords_update (m : Memory) (p k : Address) (v : Word) (i : Nat)
    (h : ∀ j, j < i → limbAddr p j ≠ k) :
    readWords (update m k v) p i = readWords m p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [readWords, readWords, ih (fun j hj => h j (by omega)),
      update_other _ _ _ _ (h i (by omega))]

private def HasPointers (p : Params) (s : State) : Prop :=
  s.ptr .px = p .x ∧ s.ptr .py = p .y ∧ s.ptr .pz = p .z

private theorem run_prologue (p : Params) (s : State) (alive : s.halted = false) :
    let s' := run p s prologue
    HasPointers p s' ∧ s'.halted = false ∧ s'.mem = s.mem := by
  simp [run, prologue, step, alive, stepActive, HasPointers, update]

private theorem run_limb (p : Params) (s : State) (i : Nat) (alive : s.halted = false) :
    let c := if i != 0 then s.cc else 0
    let t := add32 (s.mem (limbAddr (s.ptr .px) i)) (s.mem (limbAddr (s.ptr .py) i)) c
    let s' := run p s (limbCode i)
    s'.ptr = s.ptr ∧ s'.halted = false ∧
    s'.mem = update s.mem (limbAddr (s.ptr .pz) i) t.1 ∧ s'.cc = t.2 := by
  have hl := congrArg Prod.fst (datapath_agrees (s.mem (limbAddr (s.ptr .px) i))
    (s.mem (limbAddr (s.ptr .py) i)) (if i != 0 then s.cc else 0))
  have hc := congrArg Prod.snd (datapath_agrees (s.mem (limbAddr (s.ptr .px) i))
    (s.mem (limbAddr (s.ptr .py) i)) (if i != 0 then s.cc else 0))
  simp only [run, limbCode, List.foldl_cons, List.foldl_nil, step, alive, Bool.false_eq_true,
    ↓reduceIte, stepActive, readOperand, update_same,
    update_other _ _ _ _ (show Reg.a ≠ Reg.b by decide), limbAddr]
  exact ⟨trivial, trivial, congrArg (update s.mem (limbAddr (s.ptr .pz) i)) hl, hc⟩

private theorem run_epilogue (p : Params) (s : State) (n : Nat) (alive : s.halted = false) :
    let s' := run p s (epilogue n)
    s'.halted = true ∧ s'.mem = update s.mem (limbAddr (s.ptr .pz) n) (s.cc.setWidth 32) := by
  simp only [run, epilogue, List.foldl_cons, List.foldl_nil, step, alive, Bool.false_eq_true,
    ↓reduceIte, stepActive, readOperand, update_same, limbAddr, tail_word, and_self]

private structure Invariant (p : Params) (n : Nat) (x y : Limbs) (i : Nat) (s : State) : Prop where
  ptr : HasPointers p s
  alive : s.halted = false
  input : Initialized p n s x y
  output : readWords s.mem (p .z) i = (ripple x y i).1
  carry : i ≠ 0 → s.cc = (ripple x y i).2

private theorem run_body {p : Params} {n : Nat} (layout : ValidLayout p n)
    {s : State} {x y : Limbs} (alive : s.halted = false) (input : Initialized p n s x y)
    (i : Nat) (hi : i ≤ n) : Invariant p n x y i (run p s (prologue ++ body i)) := by
  induction i with
  | zero =>
    simp only [body, List.append_nil]
    obtain ⟨ptr, halt, mem⟩ := run_prologue p s alive
    refine ⟨ptr, halt, ?_, rfl, by simp⟩
    simpa only [Initialized, mem] using input
  | succ i ih =>
    have inv := ih (by omega)
    let before := run p s (prologue ++ body i)
    let after := run p before (limbCode i)
    have hbefore : Invariant p n x y i before := inv
    obtain ⟨hpx, hpy, hpz⟩ := hbefore.ptr
    have hcin : (if i != 0 then before.cc else 0) = (ripple x y i).2 := by
      cases i with
      | zero => rfl
      | succ i => simpa using hbefore.carry (Nat.succ_ne_zero i)
    have hstep := run_limb p before i hbefore.alive
    let t := add32 (x i) (y i) (ripple x y i).2
    have hmem : after.mem = update before.mem (limbAddr (p .z) i) t.1 := by
      simpa only [hpx, hpy, hpz, hcin, hbefore.input.1 i (by omega), hbefore.input.2 i (by omega)]
        using hstep.2.2.1
    rw [body, ← List.append_assoc, run_append]
    change Invariant p n x y (i+1) after
    refine ⟨?_, hstep.2.1, ⟨?_, ?_⟩, ?_, ?_⟩
    · change HasPointers p after
      unfold HasPointers
      rw [show after.ptr = before.ptr from hstep.1]
      exact hbefore.ptr
    · intro j hj
      rw [hmem, update_other _ _ _ _ (layout.xSeparate j i hj (by omega))]
      exact hbefore.input.1 j hj
    · intro j hj
      rw [hmem, update_other _ _ _ _ (layout.ySeparate j i hj (by omega))]
      exact hbefore.input.2 j hj
    · rw [readWords, hmem, update_same, readWords_update, hbefore.output]
      · rfl
      · exact fun j hj => zDistinct layout (by omega) (by omega) (by omega)
    · intro _
      simpa only [hpx, hpy, hcin, hbefore.input.1 i (by omega), hbefore.input.2 i (by omega), ripple]
        using hstep.2.2.2

/-- Run the very same typed instruction stream the renderer consumes. Its
    `n+1` output words are the source's `n` result limbs followed by the
    zero-extended carry. No initial register or CC values are required. -/
theorem lowering_preserves_source {p : Params} {s : State} {x y : Limbs} {n : Nat}
    (positive : 1 ≤ n) (_bounded : n ≤ 32) (layout : ValidLayout p n)
    (alive : s.halted = false) (input : Initialized p n s x y) :
    let final := run p s (lower n)
    let src := ripple x y n
    final.halted = true ∧ readWords final.mem (p .z) n = src.1 ∧
    final.mem (limbAddr (p .z) n) = src.2.setWidth 32 := by
  have inv := run_body layout alive input n (Nat.le_refl n)
  change Invariant p n x y n (run p s (prologue ++ body n)) at inv
  let mid := run p s (prologue ++ body n)
  have ht := run_epilogue p mid n inv.alive
  have hc := inv.carry (by omega)
  obtain ⟨_, _, hpz⟩ := inv.ptr
  unfold lower
  rw [run_append]
  refine ⟨ht.1, ?_, ?_⟩
  · rw [ht.2, hpz, readWords_update, inv.output]
    exact fun j hj => zDistinct layout (by omega) (by omega) (by omega)
  · rw [ht.2, hpz, update_same, hc]

/-- The full output buffer has `n+1` limbs, with the carry last. -/
theorem lowering_output_buffer {p : Params} {s : State} {x y : Limbs} {n : Nat}
    (positive : 1 ≤ n) (bounded : n ≤ 32) (layout : ValidLayout p n)
    (alive : s.halted = false) (input : Initialized p n s x y) :
    readWords (run p s (lower n)).mem (p .z) (n+1) =
      (ripple x y n).1 ++ [(ripple x y n).2.setWidth 32] := by
  obtain ⟨_, hout, hc⟩ := lowering_preserves_source positive bounded layout alive input
  rw [readWords, hout, hc]

/-- Natural-number interpretation of least-significant-first 32-bit limbs. -/
def decode : List Word → Nat
  | [] => 0
  | w :: ws => w.toNat + radix * decode ws

/-- The weights of an input stream truncated to `n` limbs. -/
def inputValue (x : Limbs) : Nat → Nat
  | 0 => 0
  | i+1 => inputValue x i + radix^i * (x i).toNat

private theorem decode_snoc (ws : List Word) (w : Word) :
    decode (ws ++ [w]) = decode ws + radix^ws.length * w.toNat := by
  induction ws with
  | nil => simp [decode]
  | cons lo ws ih =>
    simp [decode, ih, Nat.pow_succ', Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem readWords_length (m : Memory) (p : Address) (n : Nat) :
    (readWords m p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [readWords, ih]

theorem inputValue_eq_decode {m : Memory} {p : Address} {n : Nat} {x : Limbs}
    (h : ∀ i, i < n → m (limbAddr p i) = x i) :
    inputValue x n = decode (readWords m p n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readWords, decode_snoc, readWords_length, h n (Nat.lt_succ_self _), inputValue,
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private theorem ripple_length (x y : Limbs) (n : Nat) : (ripple x y n).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ripple, ih]

/-- The sum of two u32 values and a valid one-bit carry fits in 33 bits;
    Euclidean division therefore gives the precise output carry, not a
    truncated value of a larger quotient. -/
theorem add32_value (a b : Word) (c : Carry) :
    (add32 a b c).1.toNat + radix * (add32 a b c).2.toNat = a.toNat + b.toNat + c.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  let t := a.toNat + b.toNat + c.toNat
  have ht : t / radix < 2 := by
    change (a.toNat + b.toNat + c.toNat) / 2^32 < 2
    omega
  change (BitVec.ofNat 32 t).toNat + radix * (BitVec.ofNat 1 (t / radix)).toNat = t
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  exact Nat.mod_add_div t radix

/-- Integer arithmetic endpoint for the restricted source IR. -/
theorem ripple_value (x y : Limbs) (n : Nat) :
    decode (ripple x y n).1 + radix^n * (ripple x y n).2.toNat =
      inputValue x n + inputValue y n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    let t := add32 (x i) (y i) (ripple x y i).2
    change decode ((ripple x y i).1 ++ [t.1]) + radix^(i+1) * t.2.toNat =
      (inputValue x i + radix^i * (x i).toNat) + (inputValue y i + radix^i * (y i).toNat)
    rw [decode_snoc, ripple_length, Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add,
      show t.1.toNat + radix * t.2.toNat = _ from add32_value _ _ _]
    simp only [Nat.mul_add, ← Nat.add_assoc]
    calc
      _ = (decode (ripple x y i).1 + radix^i * (ripple x y i).2.toNat) +
          radix^i * (x i).toNat + radix^i * (y i).toNat := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl

/-- Integer arithmetic endpoint for executed PTX. All values are decoded
    directly from the modeled memory: two input vectors before execution,
    and `n` result words plus a u32 carry word afterwards. The memory's
    contents, including the previous output words, are arbitrary. -/
theorem lowering_value {p : Params} {s : State} {n : Nat}
    (positive : 1 ≤ n) (bounded : n ≤ 32) (layout : ValidLayout p n)
    (alive : s.halted = false) :
    let final := run p s (lower n)
    decode (readWords final.mem (p .z) n) +
      2^(32*n) * (final.mem (limbAddr (p .z) n)).toNat =
      decode (readWords s.mem (p .x) n) + decode (readWords s.mem (p .y) n) := by
  let x i := s.mem (limbAddr (p .x) i)
  let y i := s.mem (limbAddr (p .y) i)
  have input : Initialized p n s x y := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨_, hout, hc⟩ := lowering_preserves_source positive bounded layout alive input
  dsimp only
  rw [hout, hc, BitVec.toNat_setWidth_of_le (by decide : 1 ≤ 32), Nat.pow_mul,
    ← inputValue_eq_decode input.1, ← inputValue_eq_decode input.2]
  exact ripple_value x y n

/-- Equivalently, decoding all `n+1` words in the output buffer already
    includes the weighted carry in the last word. -/
theorem lowering_packed_value {p : Params} {s : State} {n : Nat}
    (positive : 1 ≤ n) (bounded : n ≤ 32) (layout : ValidLayout p n)
    (alive : s.halted = false) :
    decode (readWords (run p s (lower n)).mem (p .z) (n+1)) =
      decode (readWords s.mem (p .x) n) + decode (readWords s.mem (p .y) n) := by
  rw [readWords, decode_snoc, readWords_length]
  simpa only [Nat.pow_mul] using lowering_value positive bounded layout alive

private def exampleParams : Params
  | .x => 0
  | .y => 128
  | .z => 256

/-- The layout hypotheses impose no restriction on the mathematical input
    vectors: every pair can be installed in a separate, valid memory image. -/
theorem inputs_realizable (n : Nat) (bounded : n ≤ 32) (x y : Limbs) :
    ∃ p s, ValidLayout p n ∧ s.halted = false ∧ Initialized p n s x y := by
  have hx (i : Nat) (hi : i ≤ n) : (limbAddr (exampleParams .x) i).toNat = 4*i := by
    rw [limbAddr_toNat _ _ (by change 0 + 4*i < 2^64; omega)]
    exact Nat.zero_add _
  have hy (i : Nat) (hi : i ≤ n) : (limbAddr (exampleParams .y) i).toNat = 128 + 4*i := by
    exact limbAddr_toNat _ _ (by change 128 + 4*i < 2^64; omega)
  have hz (i : Nat) (hi : i ≤ n) : (limbAddr (exampleParams .z) i).toNat = 256 + 4*i := by
    exact limbAddr_toNat _ _ (by change 256 + 4*i < 2^64; omega)
  let mem : Memory := fun a => if a.toNat < 128 then x (a.toNat / 4) else y ((a.toNat - 128) / 4)
  refine ⟨exampleParams, ⟨fun _ => 0, fun _ => 0, 0, mem, false⟩, ?_, rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q; cases q <;> decide
    · change 0 + 4*n ≤ 2^64; omega
    · change 128 + 4*n ≤ 2^64; omega
    · change 256 + 4*(n+1) ≤ 2^64; omega
    · intro i j hi hj h
      have h' := congrArg BitVec.toNat h
      rw [hx i (by omega), hz j hj] at h'
      omega
    · intro i j hi hj h
      have h' := congrArg BitVec.toNat h
      rw [hy i (by omega), hz j hj] at h'
      omega
  · intro i hi
    change mem (limbAddr (exampleParams .x) i) = x i
    simp only [mem, hx i (by omega), ite_eq_left (show 4*i < 128 by omega)]
    congr 1
    omega
  · intro i hi
    change mem (limbAddr (exampleParams .y) i) = y i
    simp only [mem, hy i (by omega), ite_eq_right (show ¬ (128 + 4*i < 128) by omega)]
    congr 1
    omega

end PtxProof
