import Proofs.Kern.Launch

/-! A PTX subset machine for one thread.

The machine has its own syntax and meaning and does not mention the Go
subset. A thread has virtual u32 and u64 registers, predicate registers
and a program counter into a list of instructions in which labels are
ordinary entries. Kernel parameters and the special registers `%tid.x`,
`%ntid.x`, `%ctaid.x`, `%ctaid.y` are constants of the thread. Global
memory is the shared cell memory of `Kern.Memory`: `ld.global.u32` and
`st.global.u32` take a 64-bit address from a register. The meaning of each
instruction follows the PTX ISA manual section named beside it. -/
namespace Kern.Ptx

/-- Register names, used for both the u32 and the u64 register file. -/
inductive Reg
  | var (v : Nat)
  | buf (b : Nat)
  | tmp
  deriving DecidableEq

inductive Operand (w : Width)
  | reg (r : Reg)
  | imm (n : Val w)

inductive Special | tidX | ntidX | ctaidX | ctaidY

/-- `add`, `sub`, `mul.lo` (9.7.1.1-3) and `and`, `or`, `xor` (9.7.9.1-3). -/
inductive Arith | add | sub | mulLo | and | or | xor

/-- `shl` (9.7.9.8) and the unsigned `shr` (9.7.9.9). -/
inductive Shift | shl | shr

/-- `setp` comparisons (9.7.7.2). Every `setp` of this machine has type
    `.u32` or `.u64`, at which `lt`, `le`, `gt`, `ge` compare unsigned. -/
inductive Cond | eq | ne | lt | le | gt | ge

inductive Instr
  /-- `ld.param.u32/.u64 d, [param];` -/
  | ldParam (w : Width) (dst : Reg) (param : Nat)
  /-- `mov.u32 d, %tid.x;` and the other special registers -/
  | movSpecial (dst : Reg) (s : Special)
  /-- `mov.u32/.u64 d, a;` -/
  | mov (w : Width) (dst : Reg) (a : Operand w)
  | arith (w : Width) (op : Arith) (dst : Reg) (a b : Operand w)
  /-- the shift amount is a u32 operand at either width -/
  | shift (w : Width) (op : Shift) (dst : Reg) (a : Operand w) (count : Operand .w32)
  /-- `cvt.u64.u32 d, a;` -/
  | zext (dst src : Reg)
  /-- `cvt.u32.u64 d, a;` -/
  | trunc (dst src : Reg)
  /-- `setp.CMP.u32/.u64 p, a, b;` -/
  | setp (w : Width) (c : Cond) (p : Nat) (a b : Operand w)
  /-- `ld.global.u32 d, [a];` with `a` a u64 register -/
  | load (dst addr : Reg)
  /-- `st.global.u32 [a], b;` with `a` a u64 and `b` a u32 register -/
  | store (addr src : Reg)
  /-- `L:` -/
  | label (l : Nat)
  /-- `bra L;` -/
  | bra (l : Nat)
  /-- `@%p bra L;` when `sense`, `@!%p bra L;` otherwise -/
  | braIf (p : Nat) (sense : Bool) (l : Nat)
  /-- `ret;` in the entry function ends the thread (9.7.14.6) -/
  | ret

/-- The private state of a thread. -/
structure Thread where
  pc : Nat
  r32 : Reg → U32
  r64 : Reg → U64
  pred : Nat → Bool
  halted : Bool

/-- What a launch fixes for one thread: its parameter values (by position
    in the entry's parameter list, read at the declared width) and its
    special registers. -/
structure Config where
  param32 : Nat → U32
  param64 : Nat → U64
  tidX : U32
  ntidX : U32
  ctaidX : U32
  ctaidY : U32

def Config.param (cfg : Config) : (w : Width) → Nat → Val w
  | .w32 => cfg.param32
  | .w64 => cfg.param64

def Config.special (cfg : Config) : Special → U32
  | .tidX => cfg.tidX
  | .ntidX => cfg.ntidX
  | .ctaidX => cfg.ctaidX
  | .ctaidY => cfg.ctaidY

namespace Thread

def get (t : Thread) : (w : Width) → Reg → Val w
  | .w32 => t.r32
  | .w64 => t.r64

def set (t : Thread) : (w : Width) → Reg → Val w → Thread
  | .w32, r, x => {t with r32 := update t.r32 r x}
  | .w64, r, x => {t with r64 := update t.r64 r x}

def next (t : Thread) : Thread := {t with pc := t.pc + 1}

@[simp] theorem next_pc (t : Thread) : t.next.pc = t.pc + 1 := rfl
@[simp] theorem next_r32 (t : Thread) : t.next.r32 = t.r32 := rfl
@[simp] theorem next_r64 (t : Thread) : t.next.r64 = t.r64 := rfl
@[simp] theorem next_pred (t : Thread) : t.next.pred = t.pred := rfl
@[simp] theorem next_halted (t : Thread) : t.next.halted = t.halted := rfl
@[simp] theorem set_pc (t : Thread) (w : Width) (r : Reg) (x : Val w) :
    (t.set w r x).pc = t.pc := by cases w <;> rfl
@[simp] theorem set_pred (t : Thread) (w : Width) (r : Reg) (x : Val w) :
    (t.set w r x).pred = t.pred := by cases w <;> rfl
@[simp] theorem set_halted (t : Thread) (w : Width) (r : Reg) (x : Val w) :
    (t.set w r x).halted = t.halted := by cases w <;> rfl
@[simp] theorem set32_r32 (t : Thread) (r : Reg) (x : U32) :
    (t.set .w32 r x).r32 = update t.r32 r x := rfl
@[simp] theorem set32_r64 (t : Thread) (r : Reg) (x : U32) : (t.set .w32 r x).r64 = t.r64 := rfl
@[simp] theorem set64_r32 (t : Thread) (r : Reg) (x : U64) : (t.set .w64 r x).r32 = t.r32 := rfl
@[simp] theorem set64_r64 (t : Thread) (r : Reg) (x : U64) :
    (t.set .w64 r x).r64 = update t.r64 r x := rfl

end Thread

def Operand.eval (t : Thread) : {w : Width} → Operand w → Val w
  | w, .reg r => t.get w r
  | _, .imm n => n

@[simp] theorem Operand.eval_imm (t : Thread) {w : Width} (n : Val w) :
    (Operand.imm n).eval t = n := rfl
@[simp] theorem Operand.eval_reg32 (t : Thread) (r : Reg) :
    (Operand.reg r : Operand .w32).eval t = t.r32 r := rfl
@[simp] theorem Operand.eval_reg64 (t : Thread) (r : Reg) :
    (Operand.reg r : Operand .w64).eval t = t.r64 r := rfl

/-- `d = a + b`, `d = a - b`, the low half of `a * b`, and the bitwise
    operations, all at the instruction width. -/
def Arith.eval : Arith → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mulLo, a, b => BitVec.ofNat n (a.toNat * b.toNat)
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

/-- Zero-filling shifts; "shift amounts greater than the register width N
    are clamped to N". -/
def Shift.eval : Shift → BitVec n → U32 → BitVec n
  | .shl, a, c => a <<< (min c.toNat n)
  | .shr, a, c => a >>> (min c.toNat n)

def Cond.eval : Cond → BitVec n → BitVec n → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a.toNat < b.toNat)
  | .le, a, b => decide (a.toNat ≤ b.toNat)
  | .gt, a, b => decide (b.toNat < a.toNat)
  | .ge, a, b => decide (b.toNat ≤ a.toNat)

/-- Position of the first definition of label `l`. -/
def findLabel : List Instr → Nat → Option Nat
  | [], _ => none
  | .label l' :: rest, l => if l' = l then some 0 else (findLabel rest l).map (· + 1)
  | _ :: rest, l => (findLabel rest l).map (· + 1)

/-- The step of instruction `ins` in thread `t`. A branch to a label that
    the program does not define has no step. -/
def Instr.act (code : List Instr) (cfg : Config) (t : Thread) : Instr → Option (Action Thread)
  | .ldParam w dst p => some (.internal (t.set w dst (cfg.param w p)).next)
  | .movSpecial dst s => some (.internal (t.set .w32 dst (cfg.special s)).next)
  | .mov w dst a => some (.internal (t.set w dst (a.eval t)).next)
  | .arith w op dst a b => some (.internal (t.set w dst (op.eval (a.eval t) (b.eval t))).next)
  | .shift w op dst a c => some (.internal (t.set w dst (op.eval (a.eval t) (c.eval t))).next)
  | .zext dst src => some (.internal (t.set .w64 dst ((t.r32 src).setWidth 64)).next)
  | .trunc dst src => some (.internal (t.set .w32 dst ((t.r64 src).setWidth 32)).next)
  | .setp _ c p a b =>
    some (.internal {t with pred := update t.pred p (c.eval (a.eval t) (b.eval t)), pc := t.pc + 1})
  | .load dst a => some (.load (t.r64 a) (fun v => (t.set .w32 dst v).next))
  | .store a src => some (.store (t.r64 a) (t.r32 src) t.next)
  | .label _ => some (.internal t.next)
  | .bra l => (findLabel code l).map (fun pc => .internal {t with pc := pc})
  | .braIf p sense l =>
    if t.pred p = sense then (findLabel code l).map (fun pc => .internal {t with pc := pc})
    else some (.internal t.next)
  | .ret => some (.internal {t with halted := true})

/-- Fetch the instruction at the program counter and perform it. A halted
    thread, or one whose program counter is outside the code, has no step. -/
def act (code : List Instr) (cfg : Config) (t : Thread) : Option (Action Thread) :=
  if t.halted then none else code[t.pc]?.bind (Instr.act code cfg t)

/-- The small-step semantics of one thread of `code` under `cfg`. -/
def system (code : List Instr) (cfg : Config) : System Thread where
  act := act code cfg
  halted := (·.halted)
  halted_act := by intro t h; simp [act, h]

end Kern.Ptx
