import Proofs.Kern.Sem
import Proofs.Kern.Ptx

/-! Lowering of a kernel to the PTX subset.

u32 variable `v` lives in u32 register `var v` and u64 variable `v` in u64
register `var v`; the base address of buffer `b` is in u64 register `buf b`.
One u32, one u64 and one predicate temporary serve buffer accesses, literal
stores and conditions. Labels are numbered from a counter threaded through
the statement, so every label of a kernel is defined once. -/
namespace Kern
open Ptx

def Opd.ptx : {w : Width} → Opd w → Operand w
  | _, .var v => .reg (.var v)
  | _, .lit n => .imm n

def BinOp.ptx : BinOp → Arith
  | .add => .add | .sub => .sub | .mul => .mulLo | .and => .and | .or => .or | .xor => .xor

def ShiftOp.ptx : ShiftOp → Shift
  | .shl => .shl | .shr => .shr

def Cmp.ptx : Cmp → Cond
  | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge | .eq => .eq | .ne => .ne

/-- Leave `base b + 4*i` in the u64 temporary. -/
def addrCode (b : Nat) : Opd .w32 → List Instr
  | .var v => [.zext .tmp (.var v), .shift .w64 .shl .tmp (.reg .tmp) (.imm 2),
      .arith .w64 .add .tmp (.reg .tmp) (.reg (.buf b))]
  | .lit n => [.arith .w64 .add .tmp (.reg (.buf b)) (.imm (BitVec.ofNat 64 (4 * n.toNat)))]

/-- An instruction with no effect on variables: it sets the u32 temporary. -/
def nop : Instr := .mov .w32 .tmp (.imm 0)

/-- Keeps a label from directly following another label: a `nop` when the
    code before a closing label ends in a label (or, after a label, is empty). -/
def pad (afterLabel : Bool) (c : List Instr) : List Instr :=
  match c.getLast? with
  | some (.label _) => [nop]
  | some _ => []
  | none => if afterLabel then [nop] else []

/-- Code of a statement and the next unused label, given the first unused label. -/
def lower : Stmt → Nat → List Instr × Nat
  | .skip, n => ([], n)
  | .seq s t, n =>
    let r := lower s n
    let r' := lower t r.2
    (r.1 ++ r'.1, r'.2)
  | .decl w v x, n => ([.mov w (.var v) (.imm x)], n)
  | .assign w v a, n => ([.mov w (.var v) a.ptx], n)
  | .bin w v op a b, n => ([.arith w op.ptx (.var v) a.ptx b.ptx], n)
  | .shift w v op a c, n => ([.shift w op.ptx (.var v) a.ptx (.imm c)], n)
  | .widen v (.var x), n => ([.zext (.var v) (.var x)], n)
  | .widen v (.lit x), n => ([.mov .w64 (.var v) (.imm (x.setWidth 64))], n)
  | .narrow v (.var x), n => ([.trunc (.var v) (.var x)], n)
  | .narrow v (.lit x), n => ([.mov .w32 (.var v) (.imm (x.setWidth 32))], n)
  | .load v b i, n => (addrCode b i ++ [.load (.var v) .tmp], n)
  | .store b i (.var x), n => (addrCode b i ++ [.store .tmp (.var x)], n)
  | .store b i (.lit x), n => (addrCode b i ++ [.mov .w32 .tmp (.imm x), .store .tmp .tmp], n)
  | .ifThen w c a b t, n =>
    let r := lower t (n+1)
    ([.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ r.1 ++ pad false r.1 ++ [.label n], r.2)
  | .ifElse w c a b t e, n =>
    let r := lower t (n+2)
    let r' := lower e r.2
    ([.setp w c.ptx 0 a.ptx b.ptx, .braIf 0 false n] ++ r.1 ++ [.bra (n+1), .label n] ++
      r'.1 ++ pad true r'.1 ++ [.label (n+1)], r'.2)
  | .loop i a b body, n =>
    let r := lower body (n+2)
    ([.mov .w32 (.var i) a.ptx, .bra (n+1), .label n] ++ r.1 ++
      [.arith .w32 .add (.var i) (.reg (.var i)) (.imm 1), .label (n+1),
       .setp .w32 .lt 0 (.reg (.var i)) b.ptx, .braIf 0 true n], r.2)

/-- `ld.param` for parameters `first .. first+n-1` into registers `reg 0 .. reg (n-1)`. -/
def paramCode (w : Width) (reg : Nat → Reg) (first : Nat) : Nat → List Instr
  | 0 => []
  | n+1 => paramCode w reg first n ++ [.ldParam w (reg n) (first + n)]

/-- The thread's `tx`: its x index in the whole grid, modulo `2^32`. -/
def Ptx.Config.tx (cfg : Config) : U32 := cfg.ctaidX * cfg.ntidX + cfg.tidX

/-- The thread's `ty`: the y index of its block. -/
def Ptx.Config.ty (cfg : Config) : U32 := cfg.ctaidY

/-- `tx = %ctaid.x * %ntid.x + %tid.x` and `ty = %ctaid.y`. -/
def coordCode : List Instr :=
  [.movSpecial (.var 0) .ctaidX, .movSpecial .tmp .ntidX,
   .arith .w32 .mulLo (.var 0) (.reg (.var 0)) (.reg .tmp),
   .movSpecial .tmp .tidX,
   .arith .w32 .add (.var 0) (.reg (.var 0)) (.reg .tmp),
   .movSpecial (.var 1) .ctaidY]

/-- Thread coordinates, then the parameters: buffer bases, then scalars. -/
def prologue (k : Kernel) : List Instr :=
  coordCode ++ paramCode .w64 .buf 0 k.bufs.length ++
  paramCode .w32 (fun j => .var (2 + j)) k.bufs.length k.scalars.length

/-- The whole entry function: parameters are numbered buffers first, then scalars. -/
def lowerKernel (k : Kernel) : List Instr :=
  prologue k ++ (lower k.body 0).1 ++ [.ret]

end Kern
