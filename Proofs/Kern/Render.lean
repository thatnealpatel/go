import Proofs.Kern.Lower

/-! PTX text of a lowered kernel, in the style of `add256.ptx`: one
directive or instruction per line.

Every form the renderer can print, with the section of the PTX ISA manual
(release 9.5 of the documentation) that defines it:

* `.version 7.1`, `.target sm_86`, `.address_size 64` (11.1.1-3; 13.23:
  ISA 7.1 adds `sm_86`)
* `.visible .entry name(.param .u64 a, ..., .param .u32 n) { ... }`
  (11.3.1, 11.7.2, 5.1.6.1)
* `.reg .u64 %b0, ...;`, `.reg .u32 %r0, ...;`, `.reg .pred %p0;` (5.1.1, 5.4.1)
* `ld.param.u64 d, [name];`, `ld.param.u32 d, [name];` (9.7.10.8)
* `mov.u32 d, %tid.x;` and `%ntid.x`, `%ctaid.x`, `%ctaid.y` (9.7.10.3; 10.1, 10.2, 10.6)
* `mov.u32 d, a;`, `mov.u64 d, a;` with a register or an integer constant (9.7.10.3, 4.5.1)
* `add.u32`, `add.u64`, `sub.u32`, `sub.u64`, `mul.lo.u32`, `mul.lo.u64` (9.7.1.1-3)
* `and.b32`, `and.b64`, `or.b32`, `or.b64`, `xor.b32`, `xor.b64` (9.7.9.1-3)
* `shl.b32`, `shl.b64` (9.7.9.8), `shr.u32`, `shr.u64` (9.7.9.9), count an
  integer constant
* `cvt.u64.u32 d, a;`, `cvt.u32.u64 d, a;` (9.7.10.24, 6.5)
* `setp.eq`, `.ne`, `.lt`, `.le`, `.gt`, `.ge` with type `.u32` or `.u64`
  (9.7.7.2: at an unsigned type these compare unsigned)
* `ld.global.u32 d, [a];`, `st.global.u32 [a], b;` with the address in a
  u64 register (9.7.10.8, 9.7.10.11, 6.4.1)
* `L<n>:` on its own line before an instruction (4.3), `bra L<n>;`,
  `@%p0 bra L<n>;`, `@!%p0 bra L<n>;` (9.3, 9.7.14.3), `ret;` (9.7.14.6)

The lowering (`pad`) keeps every label line directly before an instruction,
never before another label or the closing brace; `Proofs/test_compile.py`
checks this on every registered kernel. It is not a Lean theorem, and the
semantics does not depend on it. -/
namespace Kern
open Ptx

namespace Ptx

/-- u32 registers are `%r<v>` and `%t`; u64 registers are `%d<v>`, the buffer
    bases `%b<b>` and `%a`. -/
def Reg.text : Width → Reg → String
  | .w32, .var v => s!"%r{v}"
  | .w32, .buf b => s!"%rb{b}"
  | .w32, .tmp => "%t"
  | .w64, .var v => s!"%d{v}"
  | .w64, .buf b => s!"%b{b}"
  | .w64, .tmp => "%a"

def Operand.text : {w : Width} → Operand w → String
  | w, .reg r => r.text w
  | _, .imm n => toString n.toNat

def Special.text : Special → String
  | .tidX => "%tid.x" | .ntidX => "%ntid.x" | .ctaidX => "%ctaid.x" | .ctaidY => "%ctaid.y"

/-- Type suffix of the unsigned integer instructions. -/
def utype : Width → String
  | .w32 => "u32" | .w64 => "u64"

/-- Type suffix of the bit-size instructions (`and`, `or`, `xor`, `shl`). -/
def btype : Width → String
  | .w32 => "b32" | .w64 => "b64"

def Arith.text (w : Width) : Arith → String
  | .add => s!"add.{utype w}" | .sub => s!"sub.{utype w}" | .mulLo => s!"mul.lo.{utype w}"
  | .and => s!"and.{btype w}" | .or => s!"or.{btype w}" | .xor => s!"xor.{btype w}"

def Shift.text (w : Width) : Shift → String
  | .shl => s!"shl.{btype w}" | .shr => s!"shr.{utype w}"

def Cond.text : Cond → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"

def labelText (l : Nat) : String := s!"L{l}"

def predText (p : Nat) : String := s!"%p{p}"

/-- `param` gives the entry's parameter names by position. -/
def Instr.text (param : Nat → String) : Instr → String
  | .ldParam w dst p => s!"ld.param.{utype w} {dst.text w}, [{param p}];"
  | .movSpecial dst s => s!"mov.u32 {dst.text .w32}, {s.text};"
  | .mov w dst a => s!"mov.{utype w} {dst.text w}, {a.text};"
  | .arith w op dst a b => s!"{op.text w} {dst.text w}, {a.text}, {b.text};"
  | .shift w op dst a c => s!"{op.text w} {dst.text w}, {a.text}, {c.text};"
  | .zext dst src => s!"cvt.u64.u32 {dst.text .w64}, {src.text .w32};"
  | .trunc dst src => s!"cvt.u32.u64 {dst.text .w32}, {src.text .w64};"
  | .setp w c p a b => s!"setp.{c.text}.{utype w} {predText p}, {a.text}, {b.text};"
  | .load dst a => s!"ld.global.u32 {dst.text .w32}, [{a.text .w64}];"
  | .store a src => s!"st.global.u32 [{a.text .w64}], {src.text .w32};"
  | .label l => s!"{labelText l}:"
  | .bra l => s!"bra {labelText l};"
  | .braIf p sense l => (if sense then "@" else "@!") ++ s!"{predText p} bra {labelText l};"
  | .ret => "ret;"

end Ptx

/-- Lower-case ASCII letters of the Go name. -/
def Kernel.entryName (k : Kernel) : String := k.name.toLower

def Kernel.paramNames (k : Kernel) : List String := k.bufs ++ k.scalars

/-- Every register the lowering can use is declared: all variables, all
    buffer bases, and the three temporaries. -/
def Kernel.regDecls (k : Kernel) : List String :=
  let list (w : Width) (regs : List Reg) : String := ", ".intercalate (regs.map (·.text w))
  [s!".reg .u64 {list .w64 ((List.range k.bufs.length).map .buf ++
      (List.range k.locals64.length).map .var ++ [.tmp])};",
   s!".reg .u32 {list .w32 ((List.range k.n32).map .var ++ [.tmp])};",
   s!".reg .pred {predText 0};"]

private def Kernel.paramDecls (k : Kernel) (param : Nat → String) : List String :=
  let decls := (List.range k.bufs.length).map (fun i => s!".param .u64 {param i}") ++
    (List.range k.scalars.length).map (fun i => s!".param .u32 {param (k.bufs.length + i)}")
  match decls.reverse with
  | [] => []
  | last :: init => (init.reverse.map (· ++ ",")) ++ [last]

/-- The PTX module of a kernel. PTX ISA 7.1 is the minimum for `sm_86`. -/
private def Kernel.renderPtx (k : Kernel) (entry : String) (param : Nat → String) : String :=
  "\n".intercalate (
    [".version 7.1", ".target sm_86", ".address_size 64", s!".visible .entry {entry}("] ++
    k.paramDecls param ++ [")", "{"] ++ k.regDecls ++
    (lowerKernel k).map (Instr.text param) ++ ["}", ""])

/-- Preserve the published names of the registered kernels and their parameters. -/
def Kernel.ptx (k : Kernel) : String := k.renderPtx k.entryName (k.paramNames.getD · "_")

/-- Separate user identifiers from PTX keywords, labels, and parameter names. The entry prefix is followed by the ASCII Go identifier. -/
def Kernel.userPtx (k : Kernel) : String := k.renderPtx ("gompile_" ++ k.name) (fun i => s!"gp{i}")

end Kern
