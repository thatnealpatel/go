import Proofs.PtxProof.Go

namespace PtxProof

private def paramName : Param → String
  | .x => "x"
  | .y => "y"
  | .z => "z"

private def ptrName : Ptr → String
  | .px => "%px"
  | .py => "%py"
  | .pz => "%pz"

private def regName : Reg → String
  | .a => "%a"
  | .b => "%b"
  | .r => "%r"

private def operandText : Operand → String
  | .reg src => regName src
  | .imm w => toString w.toNat

private def addressText (base : Ptr) (offset : Nat) : String :=
  s!"[{ptrName base}+{offset}]"

private def opcode (readCC writeCC : Bool) : String :=
  (if readCC then "addc" else "add") ++ (if writeCC then ".cc.u32" else ".u32")

def renderInstr : Instr → String
  | .ldParam dst src => s!"ld.param.u64 {ptrName dst}, [{paramName src}];"
  | .ldGlobal dst base offset => s!"ld.global.u32 {regName dst}, {addressText base offset};"
  | .stGlobal base offset src => s!"st.global.u32 {addressText base offset}, {regName src};"
  | .add dst a b readCC writeCC =>
    s!"{opcode readCC writeCC} {regName dst}, {operandText a}, {operandText b};"
  | .ret => "ret;"

-- PTX ISA 7.1 is the minimum that permits target sm_86.
private def entryPreamble : List String :=
  [".version 7.1", ".target sm_86", ".address_size 64", ".visible .entry add_limbs(",
   ".param .u64 x,", ".param .u64 y,", ".param .u64 z", ")", "{",
   ".reg .u64 %px, %py, %pz;", ".reg .u32 %a, %b, %r;"]

def render (code : List Instr) : String :=
  String.intercalate "\n" (entryPreamble ++ code.map renderInstr ++ ["}", ""])

def canonicalPtx (n : Nat) : ByteArray := (render (lower n)).toUTF8

def matchesPtx (n : Nat) (file : ByteArray) : Bool := decide (file.data = (canonicalPtx n).data)

theorem matchesPtx_iff (n : Nat) (file : ByteArray) :
    matchesPtx n file = true ↔ file.data = (render (lower n)).toUTF8.data := by
  simp [matchesPtx, canonicalPtx]

/-- Exact bytes of the canonical Go subset AST. -/
def canonicalGo (n : Nat) : ByteArray := (Go.render (Go.canonical n)).toUTF8

/-- The optional two-file gate requires exact bytes on both sides. -/
def matchesPair (n : Nat) (ptxFile goFile : ByteArray) : Bool :=
  matchesPtx n ptxFile && decide (goFile.data = (canonicalGo n).data)

theorem matchesPair_iff (n : Nat) (ptxFile goFile : ByteArray) :
    matchesPair n ptxFile goFile = true ↔
      goFile.data = (Go.render (Go.canonical n)).toUTF8.data ∧
      ptxFile.data = (render (Go.lower (Go.canonical n))).toUTF8.data := by
  simp [matchesPair, matchesPtx_iff, canonicalGo, Go.lower_canonical, and_comm]

/-- If both files pass the exact-byte gate, they are the renderings of a
    specific Go-subset AST and its lowering. For every matched input and
    valid PTX launch state, interpreting those two programs agrees on all
    named results. This relates renderings, not an external Go/PTX parser. -/
theorem checked_pair_agrees {n : Nat} {ptxFile goFile : ByteArray}
    (positive : 1 ≤ n) (bounded : n ≤ 32) (checked : matchesPair n ptxFile goFile = true) :
    goFile.data = (Go.render (Go.canonical n)).toUTF8.data ∧
    ptxFile.data = (render (Go.lower (Go.canonical n))).toUTF8.data ∧
    ∀ {p : Params} {s : State} {x y : Limbs},
      ValidLayout p n → s.halted = false → Initialized p n s x y →
      let src := Go.exec (Go.canonical n) x y
      let final := run p s (Go.lower (Go.canonical n))
      final.halted = true ∧ readWords final.mem (p .z) n = src.1 ∧
        final.mem (limbAddr (p .z) n) = src.2 := by
  obtain ⟨hgo, hptx⟩ := (matchesPair_iff n ptxFile goFile).mp checked
  refine ⟨hgo, hptx, ?_⟩
  intro p s x y layout alive input
  rw [Go.lower_canonical, Go.exec_eq_ripple]
  exact lowering_preserves_source positive bounded layout alive input

end PtxProof
