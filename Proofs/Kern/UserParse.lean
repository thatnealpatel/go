import Proofs.Kern.Source

namespace Kern.User

private def split (s sep : String) : List String :=
  (s.split sep).toList.map String.Slice.toString

private def reserved : List String := split
  ("_ init break case chan const continue default defer else fallthrough for func go goto if " ++
   "import interface map package range return select struct switch type var " ++
   "any bool byte comparable complex64 complex128 error float32 float64 int int8 int16 int32 " ++
   "int64 rune string uint uint8 uint16 uint32 uint64 uintptr true false iota nil append cap " ++
   "clear close complex copy delete imag len make max min new panic print println real recover") " "

private def checkNames (names : List String) : Except String Unit := do
  let mut seen : List String := []
  for name in names do
    let start c := c == '_' || Char.isAlpha c
    unless (match name.toList with
      | c :: cs => start c && cs.all (fun c => start c || c.isDigit)
      | [] => false) && !reserved.contains name do
      throw s!"invalid or reserved Go name: {name}"
    if seen.contains name then throw s!"duplicate Go name: {name}"
    seen := name :: seen

private def params (pending bufs : List String) : List String →
    Except String (List String × List String)
  | [] =>
    if pending.isEmpty then .ok (bufs, []) else .error "missing parameter type"
  | field :: rest =>
    match split field " " with
    | [n] => params (n :: pending) bufs rest
    | [n, "[]uint32"] =>
      if bufs.isEmpty then params [] (n :: pending).reverse rest
      else .error "expected one group of buffer parameters"
    | [n, "uint32"] =>
      if rest.isEmpty then .ok (bufs, (n :: pending).reverse)
      else .error "scalar parameter group must be last"
    | _ => .error s!"unsupported parameter: {field}"

private def signature (name line : String) : Except String (List String × List String) := do
  let some tail := line.dropPrefix? s!"func {name}(tx, ty uint32"
    | throw s!"expected func {name}(tx, ty uint32, ...)"
  let some tail := tail.dropSuffix? ") {" | throw "expected end of kernel signature: ) {"
  if tail.isEmpty then return ([], [])
  let some args := tail.dropPrefix? ", " | throw "expected comma before kernel parameters"
  params [] [] (split args.toString ", ")

private def literal (s : String) : Except String U32 := do
  if s.length > 10 then throw s!"not a uint32 decimal literal: {s}"
  let some n := s.toNat? | throw s!"expected a uint32 decimal literal: {s}"
  unless toString n == s do throw s!"noncanonical decimal literal: {s}"
  if n ≥ 2^32 then throw s!"literal overflows uint32: {s}"
  return BitVec.ofNat 32 n

private def decl (line : String) : Except String (String × U32) := do
  let [x, ":=", rhs] := split line " " | throw s!"unsupported declaration: {line}"
  let some digits := (rhs.dropPrefix? "uint32(").bind (·.dropSuffix? ")")
    | throw "local declarations must use x := uint32(decimal)"
  return (x, ← literal digits.toString)

private abbrev Body := StateT (List String) (Except String)

private def operand (k : Kernel) (s : String) : Body (Opd .w32) := do
  if let some v := k.names32.idxOf? s then
    modify (s :: ·)
    return .var v
  if s.toList.head?.any Char.isDigit then return .lit (← literal s)
  throw s!"expected a declared uint32 variable or decimal literal: {s}"

private def operands (k : Kernel) (a b : String) : Body (Opd .w32 × Opd .w32) := do
  let a ← operand k a
  let b ← operand k b
  -- Two untyped Go constants do not use wrapping uint32 arithmetic.
  if let (.lit _, .lit _) := (a, b) then throw "two literal operands are unsupported"
  return (a, b)

private def subscript (s : String) : Option (String × String) := do
  let [b, i] := split s "[" | none
  let i ← i.dropSuffix? "]"
  return (b, i.toString)

private def index (k : Kernel) (b i : String) : Body (Nat × Opd .w32) := do
  let some b := k.bufs.idxOf? b | throw s!"expected a declared buffer: {b}"
  let i ← operand k i
  -- A Go constant index must be representable by int, including on 32-bit Go.
  if let .lit n := i then
    if n.toNat ≥ 2^31 then throw "literal index does not fit in a 32-bit Go int"
  return (b, i)

private def binOp : String → Option BinOp
  | "+" => some .add | "-" => some .sub | "*" => some .mul
  | "&" => some .and | "|" => some .or | "^" => some .xor
  | _ => none

private def cmpOp : String → Option Cmp
  | "<" => some .lt | "<=" => some .le | ">" => some .gt
  | ">=" => some .ge | "==" => some .eq | "!=" => some .ne
  | _ => none

private def assignment (k : Kernel) (dst : String) (rhs : List String) : Body Stmt := do
  if let some (buf, ix) := subscript dst then
    let [a] := rhs | throw "store source must be a uint32 operand"
    let (b, i) ← index k buf ix
    return .store b i (← operand k a)
  let some v := k.locals32.idxOf? dst | throw s!"assignment needs a declared local: {dst}"
  let v := 2 + k.scalars.length + v
  match rhs with
  | [a] =>
    if let some (buf, ix) := subscript a then
      let (b, i) ← index k buf ix
      return .load v b i
    return .assign .w32 v (← operand k a)
  | [a, op, b] =>
    if op == "<<" || op == ">>" then
      let a@(.var _) ← operand k a | throw "shift left operand must be a uint32 variable"
      let n ← literal b
      if n.toNat ≥ 32 then throw "shift count must be below 32"
      return .shift .w32 v (if op == "<<" then .shl else .shr) a n
    let some op := binOp op | throw s!"unsupported binary operator: {op}"
    let (a, b) ← operands k a b
    return .bin .w32 v op a b
  | _ => throw "unsupported assignment expression"

private def seq (s : Stmt) : Stmt → Stmt
  | .skip => s
  | t => .seq s t

private def block (k : Kernel) : Nat → List String → Body (Stmt × List String)
  | 0, _ | _, [] => throw "missing closing brace"
  | fuel + 1, line :: rest => do
    if line == "}" || line == "} else {" then return (.skip, line :: rest)
    let (s, rest) ← match split line " " with
      | ["if", a, op, b, "{"] => do
        let some c := cmpOp op | throw s!"unsupported comparison: {op}"
        let (a, b) ← operands k a b
        let (t, afterThen) ← block k fuel rest
        match afterThen with
        | "}" :: rest => pure (Stmt.ifThen .w32 c a b t, rest)
        | "} else {" :: rest => do
          let (e, "}" :: rest) ← block k fuel rest | throw "expected } after else block"
          pure (Stmt.ifElse .w32 c a b t e, rest)
        | _ => throw "expected } or } else { after if block"
      | _ :: ":=" :: _ => throw "declarations are only allowed at the start of the function"
      | dst :: "=" :: rhs => pure (← assignment k dst rhs, rest)
      | _ => throw s!"unsupported statement: {line}"
    let (t, rest) ← block k fuel rest
    return (seq s t, rest)

/-- Read a candidate kernel from the canonical Go subset. The caller checks the exact
source bytes against `Kernel.go` and uses generated PTX symbols, not the Go spellings.
Runtime buffer bounds are not checked here. -/
def parse (name source : String) : Except String Kernel := do
  let "package kernels" :: "" :: header :: lines := split source "\n"
    | throw "expected package kernels, a blank line, and a kernel function"
  let (bufs, scalars) ← signature name header
  -- PTX 7.1 entry parameter-space limit (§11.3.1). The 8-byte buffer
  -- pointers precede the 4-byte scalars, so no alignment padding intervenes.
  if 8 * bufs.length + 4 * scalars.length > 4352 then
    throw "kernel parameters exceed the PTX 7.1 limit of 4352 bytes"
  let lines := lines.map (·.trimAsciiStart.toString)
  let (decls, lines) := lines.span fun line =>
    match split line " " with | _ :: ":=" :: _ => true | _ => false
  let locals ← decls.mapM decl
  let k : Kernel := ⟨name, bufs, scalars, locals.map Prod.fst, [], .skip⟩
  checkNames (name :: k.bufs ++ k.names32)
  let ((body, rest), reads) ← (block k lines.length lines).run []
  unless rest == ["}", ""] do throw "expected the function's closing brace and final newline"
  for x in k.locals32 do
    unless reads.contains x do throw s!"unused local: {x}"
  let decls := (locals.map Prod.snd).zipIdx.map fun (n, i) => Stmt.decl .w32 (2 + scalars.length + i) n
  return {k with body := decls.foldr seq body}

end Kern.User
