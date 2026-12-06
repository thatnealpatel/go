import Proofs.Kern.Basic

/-! Three-address Go kernels: typed syntax and its exact Go spelling.

A kernel is `func Name(tx, ty uint32, <buffers> []uint32, <scalars> uint32)`
whose body describes one thread. Variables are numbered separately per type:
u32 variable 0 is `tx`, 1 is `ty`, then the scalar parameters, then the u32
locals (declared at the top or as loop variables); u64 variables are the
u64 locals. Buffers are numbered in parameter order. The constructors fix
every operand's type, so only well-typed statements can be written. -/
namespace Kern

inductive BinOp | add | sub | mul | and | or | xor
  deriving DecidableEq, Repr

inductive ShiftOp | shl | shr
  deriving DecidableEq, Repr

inductive Cmp | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr

/-- An operand: a variable of the given width or an in-range literal. -/
inductive Opd (w : Width)
  | var (v : Nat)
  | lit (n : Val w)

inductive Stmt
  | skip
  | seq (s t : Stmt)
  /-- `v := uint32(n)` or `v := uint64(n)` -/
  | decl (w : Width) (v : Nat) (n : Val w)
  /-- `v = a` -/
  | assign (w : Width) (v : Nat) (a : Opd w)
  /-- `v = a OP b` -/
  | bin (w : Width) (v : Nat) (op : BinOp) (a b : Opd w)
  /-- `v = a << count` or `v = a >> count`, with a literal count -/
  | shift (w : Width) (v : Nat) (op : ShiftOp) (a : Opd w) (count : U32)
  /-- `v = uint64(a)` -/
  | widen (v : Nat) (a : Opd .w32)
  /-- `v = uint32(a)` -/
  | narrow (v : Nat) (a : Opd .w64)
  /-- `v = buf[i]` -/
  | load (v : Nat) (buf : Nat) (i : Opd .w32)
  /-- `buf[i] = a` -/
  | store (buf : Nat) (i : Opd .w32) (a : Opd .w32)
  /-- `if a CMP b { t }` -/
  | ifThen (w : Width) (c : Cmp) (a b : Opd w) (t : Stmt)
  /-- `if a CMP b { t } else { e }` -/
  | ifElse (w : Width) (c : Cmp) (a b : Opd w) (t e : Stmt)
  /-- `for i := a; i < b; i++ { body }` with `i` a u32 variable -/
  | loop (i : Nat) (a b : Opd .w32) (body : Stmt)

scoped infixr:60 " ;; " => Stmt.seq

structure Kernel where
  name : String
  /-- buffer parameters, `[]uint32`, in order -/
  bufs : List String
  /-- scalar parameters, `uint32`, in order -/
  scalars : List String
  /-- u32 locals, including loop variables -/
  locals32 : List String
  /-- u64 locals -/
  locals64 : List String
  body : Stmt

namespace Kernel

def names32 (k : Kernel) : List String := ["tx", "ty"] ++ k.scalars ++ k.locals32

/-- Number of u32 variables. -/
def n32 (k : Kernel) : Nat := 2 + k.scalars.length + k.locals32.length

def var (k : Kernel) : Width → Nat → String
  | .w32, v => k.names32.getD v "_"
  | .w64, v => k.locals64.getD v "_"

def buf (k : Kernel) (b : Nat) : String := k.bufs.getD b "_"

end Kernel

/-! ### Well-formedness -/

def Opd.inRange (n : Nat) : Opd w → Bool
  | .var v => decide (v < n)
  | .lit x => decide (x.toNat < 2^63)

/-- Every variable and buffer of the statement is in range: u32 variables
    below `n32`, u64 variables below `n64`, buffers below `nb`. Every
    literal is below `2^63`, so that its decimal spelling is also a signed
    64-bit integer constant of PTX. -/
def Stmt.inRange (n32 n64 nb : Nat) : Stmt → Bool
  | .skip => true
  | .seq s t => s.inRange n32 n64 nb && t.inRange n32 n64 nb
  | .decl w v x => decide (v < match w with | .w32 => n32 | .w64 => n64) &&
    decide (x.toNat < 2^63)
  | .assign w v a => let n := match w with | .w32 => n32 | .w64 => n64
    decide (v < n) && a.inRange n
  | .bin w v _ a b => let n := match w with | .w32 => n32 | .w64 => n64
    decide (v < n) && a.inRange n && b.inRange n
  | .shift w v _ a _ => let n := match w with | .w32 => n32 | .w64 => n64
    decide (v < n) && a.inRange n
  | .widen v a => decide (v < n64) && a.inRange n32
  | .narrow v a => decide (v < n32) && a.inRange n64
  | .load v b i => decide (v < n32) && decide (b < nb) && i.inRange n32
  | .store b i a => decide (b < nb) && i.inRange n32 && a.inRange n32
  | .ifThen w _ a b t => let n := match w with | .w32 => n32 | .w64 => n64
    a.inRange n && b.inRange n && t.inRange n32 n64 nb
  | .ifElse w _ a b t e => let n := match w with | .w32 => n32 | .w64 => n64
    a.inRange n && b.inRange n && t.inRange n32 n64 nb && e.inRange n32 n64 nb
  | .loop i a b body => decide (i < n32) && a.inRange n32 && b.inRange n32 && body.inRange n32 n64 nb

/-- The kernel refers only to its declared variables and buffers. -/
def Kernel.wf (k : Kernel) : Bool := k.body.inRange k.n32 k.locals64.length k.bufs.length

/-! ### Go spelling

The canonical source of a kernel, exactly as gofmt prints this subset. This
is a printer for the syntax tree; no Go parser is involved anywhere. -/

def BinOp.go : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .and => "&" | .or => "|" | .xor => "^"

def ShiftOp.go : ShiftOp → String
  | .shl => "<<" | .shr => ">>"

def Cmp.go : Cmp → String
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="

def Width.go : Width → String
  | .w32 => "uint32" | .w64 => "uint64"

def Opd.go (k : Kernel) : {w : Width} → Opd w → String
  | w, .var v => k.var w v
  | _, .lit n => toString n.toNat

/-- The lines of a statement at the given indentation. -/
def Stmt.go (k : Kernel) (ind : String) : Stmt → List String
  | .skip => []
  | .seq s t => s.go k ind ++ t.go k ind
  | .decl w v n => [s!"{ind}{k.var w v} := {w.go}({n.toNat})"]
  | .assign w v a => [s!"{ind}{k.var w v} = {a.go k}"]
  | .bin w v op a b => [s!"{ind}{k.var w v} = {a.go k} {op.go} {b.go k}"]
  | .shift w v op a c => [s!"{ind}{k.var w v} = {a.go k} {op.go} {c.toNat}"]
  | .widen v a => [s!"{ind}{k.var .w64 v} = uint64({a.go k})"]
  | .narrow v a => [s!"{ind}{k.var .w32 v} = uint32({a.go k})"]
  | .load v b i => [s!"{ind}{k.var .w32 v} = {k.buf b}[{i.go k}]"]
  | .store b i a => [s!"{ind}{k.buf b}[{i.go k}] = {a.go k}"]
  | .ifThen _ c a b t =>
    [s!"{ind}if {a.go k} {c.go} {b.go k} " ++ "{"] ++ t.go k (ind ++ "\t") ++ [ind ++ "}"]
  | .ifElse _ c a b t e =>
    [s!"{ind}if {a.go k} {c.go} {b.go k} " ++ "{"] ++ t.go k (ind ++ "\t") ++
      [ind ++ "} else {"] ++ e.go k (ind ++ "\t") ++ [ind ++ "}"]
  | .loop i a b body =>
    let i := k.var .w32 i
    [s!"{ind}for {i} := {a.go k}; {i} < {b.go k}; {i}++ " ++ "{"] ++
      body.go k (ind ++ "\t") ++ [ind ++ "}"]

def Kernel.signature (k : Kernel) : String :=
  let group (names : List String) (ty : String) : List String :=
    if names.isEmpty then [] else [", ".intercalate names ++ " " ++ ty]
  s!"func {k.name}(" ++
    ", ".intercalate (["tx, ty uint32"] ++ group k.bufs "[]uint32" ++ group k.scalars "uint32") ++
    ") {"

/-- Exact source spelling of the kernel's syntax tree. -/
def Kernel.go (k : Kernel) : String :=
  "\n".intercalate (["package kernels", "", k.signature] ++ k.body.go k "\t" ++ ["}", ""])

end Kern
