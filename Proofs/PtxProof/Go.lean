import Proofs.PtxProof

namespace PtxProof.Go

/-- The only carry expressions in this Go subset: the untyped literal `0`
    (passed as a uint32), and the named uint32 result `carry`. -/
inductive CarryArg
  | zero
  | named

def CarryArg.eval (current : Carry) : CarryArg → Carry
  | .zero => 0
  | .named => current

/-- Syntax of `z[dst], carry = bits.Add32(x[lhs], y[rhs], cin)`.
    Operand and destination indices are checked against the signature's
    array length; x and y are read-only and z is a named result. -/
structure Assign (n : Nat) where
  dst : Fin n
  lhs : Fin n
  rhs : Fin n
  cin : CarryArg

/-- A fixed named-result signature, assignments, and a terminal bare
    `return`. The return is mandatory in this grammar. -/
structure Program (n : Nat) where
  assigns : List (Assign n)

private structure Results (n : Nat) where
  z : Fin n → Word
  carry : Carry

private def initial (n : Nat) : Results n := ⟨fun _ => 0, 0⟩

/-- Evaluate the whole RHS in the old state before updating either result.
    The named uint32 carry is represented exactly by one bit internally:
    initially zero, it can only be assigned a carry from `bits.Add32`. -/
private def assign (x y : Limbs) (s : Results n) (stmt : Assign n) : Results n :=
  let t := add32 (x stmt.lhs.val) (y stmt.rhs.val) (stmt.cin.eval s.carry)
  ⟨update s.z stmt.dst t.1, t.2⟩

private def readPrefix (z : Fin n → Word) : (i : Nat) → i ≤ n → List Word
  | 0, _ => []
  | i+1, h => readPrefix z i (Nat.le_of_succ_le h) ++ [z ⟨i, h⟩]

/-- Named results start at Go zero values. The terminal bare return yields
    the current whole `z` array and a uint32 `carry`. -/
def exec (prog : Program n) (x y : Limbs) : List Word × Word :=
  let s := prog.assigns.foldl (assign x y) (initial n)
  (readPrefix s.z n (Nat.le_refl n), s.carry.setWidth 32)

private def atIndex (i : Fin n) : Assign n :=
  ⟨i, i, i, if i.val = 0 then .zero else .named⟩

private def canonicalAssigns : (i : Nat) → i ≤ n → List (Assign n)
  | 0, _ => []
  | i+1, h => canonicalAssigns i (Nat.le_of_succ_le h) ++ [atIndex ⟨i, h⟩]

def canonical (n : Nat) : Program n := ⟨canonicalAssigns n (Nat.le_refl n)⟩

private theorem readPrefix_update (z : Fin n → Word) (dst : Fin n) (w : Word)
    (i : Nat) (hi : i ≤ n) (fresh : i ≤ dst.val) :
    readPrefix (update z dst w) i hi = readPrefix z i hi := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hd : (⟨i, hi⟩ : Fin n) ≠ dst := by
      intro heq
      have heq' := congrArg Fin.val heq
      change i = dst.val at heq'
      omega
    rw [readPrefix, readPrefix, ih (by omega) (by omega), update_other _ _ _ _ hd]

private theorem exec_prefix (x y : Limbs) (i : Nat) (h : i ≤ n) :
    let s := (canonicalAssigns i h).foldl (assign x y) (initial n)
    readPrefix s.z i h = (ripple x y i).1 ∧ s.carry = (ripple x y i).2 := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    let s := (canonicalAssigns i (Nat.le_of_succ_le h)).foldl (assign x y) (initial n)
    have prev := ih (Nat.le_of_succ_le h)
    have hz : readPrefix s.z i (Nat.le_of_succ_le h) = (ripple x y i).1 := prev.1
    have hcin : (if i = 0 then CarryArg.zero else .named).eval s.carry = (ripple x y i).2 := by
      cases i with
      | zero => rfl
      | succ i => simpa [CarryArg.eval] using prev.2
    simp only [canonicalAssigns, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change readPrefix (assign x y s (atIndex ⟨i, h⟩)).z (i+1) h = _ ∧
      (assign x y s (atIndex ⟨i, h⟩)).carry = _
    simp only [assign, readPrefix, atIndex, hcin, update_same,
      readPrefix_update _ ⟨i, h⟩ _ i (Nat.le_of_succ_le h) (Nat.le_refl i), hz, ripple, and_self]

/-- Interpreting canonical Go syntax implements the restricted source IR. -/
theorem exec_eq_ripple (n : Nat) (x y : Limbs) :
    exec (canonical n) x y = ((ripple x y n).1, (ripple x y n).2.setWidth 32) := by
  obtain ⟨hz, hc⟩ := exec_prefix (n := n) x y n (Nat.le_refl n)
  simp only [exec, canonical, hz, hc]

private def lowerAssign (stmt : Assign n) : List Instr :=
  [.ldGlobal .a .px (4 * stmt.lhs.val), .ldGlobal .b .py (4 * stmt.rhs.val),
   .add .r (.reg .a) (.reg .b) (match stmt.cin with | .zero => false | .named => true) true,
   .stGlobal .pz (4 * stmt.dst.val) .r]

/-- Instruction selection for the canonical source: lower the indexed
    loads, carry choice and destination from each assignment node. The
    prologue and epilogue implement the fixed kernel ABI. This lowering
    is justified only for `canonical`, which writes every output and starts
    with a literal zero carry, so PTX need not initialize the named results. -/
def lower (prog : Program n) : List Instr :=
  (prologue ++ prog.assigns.flatMap lowerAssign) ++ epilogue n

private theorem lower_prefix (i : Nat) (hi : i ≤ n) :
    (canonicalAssigns i hi).flatMap lowerAssign = body i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [canonicalAssigns, List.flatMap_append, ih, body]
    have hstmt : lowerAssign (atIndex (⟨i, hi⟩ : Fin n)) = limbCode i := by
      by_cases h : i = 0 <;> simp [lowerAssign, atIndex, limbCode, h]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hstmt]

/-- The source-driven instruction stream is exactly the existing PTX
    lowering, not just an equivalent second program. -/
theorem lower_canonical (n : Nat) : lower (canonical n) = PtxProof.lower n := by
  simp only [lower, canonical, lower_prefix, PtxProof.lower]

private def CarryArg.text : CarryArg → String
  | .zero => "0"
  | .named => "carry"

private def renderAssign (stmt : Assign n) : String :=
  s!"\tz[{stmt.dst.val}], carry = bits.Add32(x[{stmt.lhs.val}], y[{stmt.rhs.val}], {stmt.cin.text})"

/-- Exact source spelling of the interpreted subset AST, not a Go parser. -/
def render (prog : Program n) : String :=
  let pre := ["package kernels", "", "import \"math/bits\"", "",
    s!"func Add(x, y [{n}]uint32) (z [{n}]uint32, carry uint32) " ++ "{"]
  String.intercalate "\n" (pre ++ prog.assigns.map renderAssign ++ ["\treturn", "}", ""])

end PtxProof.Go
