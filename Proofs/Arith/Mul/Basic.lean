import Std

/-! Finite sums, limb decoding, wrapping-arithmetic facts and the `uint32`
loop shared by the arithmetic models of the `MulCols` and `Carry` kernels
(`src/math/big/_gen/kernels/{mulcols,carry}.go`).

Everything here is plain arithmetic on `Nat`, `BitVec 32` and `BitVec 64`;
nothing refers to the compiler or to a source semantics. -/
namespace Arith.Mul

abbrev U32 := BitVec 32
abbrev U64 := BitVec 64

/-- A buffer of u32 cells, by cell index. -/
abbrev Buf := Nat → U32

/-! ### Finite sums -/

/-- `sum n f = f 0 + … + f (n-1)`. -/
def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sum n f + f n

@[simp] theorem sum_zero (f : Nat → Nat) : sum 0 f = 0 := rfl

theorem sum_succ (n : Nat) (f : Nat → Nat) : sum (n+1) f = sum n f + f n := rfl

theorem sum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_succ, sum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sum_eq_zero {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = 0) : sum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sum_add_fun (n : Nat) (f g : Nat → Nat) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum_succ, ih]; omega

theorem sum_mul_left (n : Nat) (a : Nat) (f : Nat → Nat) :
    sum n (fun i => a * f i) = a * sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum_succ, ih, Nat.mul_add]

theorem sum_mul_right (n : Nat) (f : Nat → Nat) (a : Nat) :
    sum n (fun i => f i * a) = sum n f * a := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_succ, ih, Nat.add_mul]

/-- Split a sum at `a`. -/
theorem sum_add (a b : Nat) (f : Nat → Nat) :
    sum (a + b) f = sum a f + sum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, sum_succ, ih, sum_succ]; omega

theorem sum_le {n : Nat} {f : Nat → Nat} {b : Nat} (h : ∀ i, i < n → f i ≤ b) :
    sum n f ≤ n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have := h n (Nat.lt_succ_self n)
    rw [sum_succ, Nat.succ_mul]; omega

/-- Terms beyond `n` that vanish do not change the sum. -/
theorem sum_extend {n m : Nat} {f : Nat → Nat} (hnm : n ≤ m)
    (h : ∀ i, n ≤ i → i < m → f i = 0) : sum m f = sum n f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [sum_add, sum_eq_zero (fun i hi => h (n + i) (Nat.le_add_right n i) (by omega))]
  rfl

/-! ### Limbs -/

/-- Value of the low `n` limbs of `x`, least significant first. -/
def value (x : Buf) : Nat → Nat
  | 0 => 0
  | n+1 => value x n + 2^(32*n) * (x n).toNat

theorem value_succ (x : Buf) (n : Nat) :
    value x (n+1) = value x n + 2^(32*n) * (x n).toNat := rfl

theorem value_congr {x y : Buf} {n : Nat} (h : ∀ i, i < n → x i = y i) :
    value x n = value y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value_succ, value_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

theorem value_eq_sum (x : Buf) (n : Nat) :
    value x n = sum n (fun i => (x i).toNat * 2^(32*i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [value_succ, sum_succ, ih, Nat.mul_comm]

/-- `n` limbs hold a value below `2^(32n)`. -/
theorem value_lt (x : Buf) (n : Nat) : value x n < 2^(32*n) := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have hx : (x n).toNat ≤ 2^32 - 1 := by have := (x n).isLt; omega
    have hm := Nat.mul_le_mul_left (2^(32*n)) hx
    have hp : 2^(32*(n+1)) = 2^(32*n) * 2^32 := by rw [Nat.mul_succ, Nat.pow_add]
    rw [value_succ, hp]
    omega

/-- Natural-number interpretation of least-significant-first 32-bit limbs. -/
def decode : List U32 → Nat
  | [] => 0
  | w :: ws => w.toNat + 2^32 * decode ws

theorem decode_snoc (ws : List U32) (w : U32) :
    decode (ws ++ [w]) = decode ws + 2^(32*ws.length) * w.toNat := by
  induction ws with
  | nil =>
    show w.toNat + 2^32 * 0 = 0 + 2^(32*0) * w.toNat
    rw [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero]
  | cons lo ws ih =>
    have hp : 2^(32 * (ws.length + 1)) = 2^32 * 2^(32*ws.length) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    show lo.toNat + 2^32 * decode (ws ++ [w]) =
      lo.toNat + 2^32 * decode ws + 2^(32 * (ws.length + 1)) * w.toNat
    rw [ih, hp, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- The `n` cells of `z` from index `base`, in order. -/
def cells (z : Buf) (base : Nat) : Nat → List U32
  | 0 => []
  | n+1 => cells z base n ++ [z (base + n)]

@[simp] theorem cells_length (z : Buf) (base n : Nat) : (cells z base n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cells, ih]

theorem decode_cells (z : Buf) (base n : Nat) :
    decode (cells z base n) = value (fun i => z (base + i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cells, decode_snoc, cells_length, ih, value_succ]

/-- Operand `j` of a buffer of `n`-limb operands: `b[j*n : (j+1)*n]`. -/
def job (b : Buf) (j n : Nat) : Buf := fun i => b (j * n + i)

/-- The value of operand `j` is the decoding of its `n` cells. -/
theorem value_job (b : Buf) (j n : Nat) : value (job b j n) n = decode (cells b (j * n) n) :=
  (decode_cells b (j * n) n).symm

/-- `z[i] = w`. -/
def store (z : Buf) (i : Nat) (w : U32) : Buf := fun k => if k = i then w else z k

@[simp] theorem store_same (z : Buf) (i : Nat) (w : U32) : store z i w i = w := by
  simp [store]

theorem store_other (z : Buf) (i : Nat) (w : U32) {k : Nat} (h : k ≠ i) : store z i w k = z k := by
  simp [store, h]

/-- `q*n + r` with `r < n` determines `q` and `r`: the cells of different
    jobs, and of different columns of a job, are different cells. -/
theorem index_inj {n q r q' r' : Nat} (hr : r < n) (hr' : r' < n)
    (e : q * n + r = q' * n + r') : q = q' ∧ r = r' := by
  have key : ∀ a b s t : Nat, a < b → s < n → a * n + s < b * n + t := fun a b s t hab hs => by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hab)
    rw [Nat.succ_mul] at this
    omega
  rcases Nat.lt_trichotomy q q' with h | h | h
  · have := key q q' r r' h hr; omega
  · subst h; exact ⟨rfl, by omega⟩
  · have := key q' q r' r h hr'; omega

/-! ### Go's operations on `uint32` and `uint64` as natural numbers -/

/-- `uint64(a)` -/
theorem widen_toNat (a : U32) : (a.setWidth 64 : U64).toNat = a.toNat := by
  have := a.isLt
  simp only [BitVec.toNat_setWidth]
  omega

/-- `uint32(a)` -/
theorem narrow_toNat (a : U64) : (a.setWidth 32 : U32).toNat = a.toNat % 2^32 := by
  simp only [BitVec.toNat_setWidth]

/-- `p & 4294967295` -/
theorem lo32_toNat (p : U64) : (p &&& 4294967295).toNat = p.toNat % 2^32 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod p.toNat 32

/-- `p >> 32` -/
theorem hi32_toNat (p : U64) : (p >>> (32 : Nat)).toNat = p.toNat / 2^32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- `p << 32` -/
theorem shl32_toNat (p : U64) : (p <<< (32 : Nat)).toNat = p.toNat * 2^32 % 2^64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-- `uint64(a) * uint64(b)` is the exact product: it never wraps. -/
theorem mul_toNat (a b : U32) :
    ((a.setWidth 64 : U64) * (b.setWidth 64 : U64)).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, widen_toNat, widen_toNat]
  apply Nat.mod_eq_of_lt
  calc a.toNat * b.toNat < 2^32 * 2^32 := Nat.mul_lt_mul'' a.isLt b.isLt
    _ = 2^64 := by decide

/-- A product of two u32 values is at most `(2^32-1)^2`. -/
theorem mul_le (a b : U32) : a.toNat * b.toNat ≤ 4294967295 * 4294967295 :=
  Nat.mul_le_mul (by have := a.isLt; omega) (by have := b.isLt; omega)

/-! ### The `for` loop -/

/-- Apply `body lo`, `body (lo+1)`, …, `body (lo+n-1)` in this order. -/
def iter (body : Nat → σ → σ) (lo : Nat) : Nat → σ → σ
  | 0, s => s
  | n+1, s => body (lo + n) (iter body lo n s)

theorem iter_succ (body : Nat → σ → σ) (lo n : Nat) (s : σ) :
    iter body lo (n+1) s = body (lo + n) (iter body lo n s) := rfl

/-- Peel the first iteration. -/
theorem iter_succ' (body : Nat → σ → σ) (lo n : Nat) (s : σ) :
    iter body lo (n+1) s = iter body (lo+1) n (body lo s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ, ih, iter_succ, show lo + 1 + n = lo + (n + 1) by omega]

/-- Loop invariants: `P k` holds after `k` iterations. -/
theorem iter_induct {body : Nat → σ → σ} {lo n : Nat} {s : σ} (P : Nat → σ → Prop)
    (h0 : P 0 s) (step : ∀ k t, k < n → P k t → P (k+1) (body (lo + k) t)) :
    P n (iter body lo n s) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact step n _ (Nat.lt_succ_self n) (ih (fun k t hk => step k t (Nat.lt_succ_of_lt hk)))

/-- Go's `for i := lo; i < hi; i++ { s = body i s }` on a `uint32` counter,
    executed for at most `fuel` iterations: test `i < hi`, run the body,
    increment `i` with wrapping `+`. -/
def forLoop (hi : U32) (body : U32 → σ → σ) : Nat → U32 → σ → σ
  | 0, _, s => s
  | fuel+1, i, s => if i.toNat < hi.toNat then forLoop hi body fuel (i + 1) (body i s) else s

/-- With enough fuel the loop stops because its condition fails, having
    run the body for the counters `i, i+1, …, hi-1` without the increment
    wrapping. -/
theorem forLoop_eq_iter (hi : U32) (body : U32 → σ → σ) (fuel : Nat) (i : U32) (s : σ)
    (h : hi.toNat - i.toNat ≤ fuel) :
    forLoop hi body fuel i s =
      iter (fun k => body (BitVec.ofNat 32 k)) i.toNat (hi.toNat - i.toNat) s := by
  induction fuel generalizing i s with
  | zero =>
    have : hi.toNat - i.toNat = 0 := by omega
    rw [this]; rfl
  | succ fuel ih =>
    rw [forLoop]
    split
    · next hlt =>
      have hhi := hi.isLt
      have hi1 : (i + 1).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
      have hn : hi.toNat - i.toNat = (hi.toNat - (i + 1).toNat) + 1 := by omega
      rw [ih (i + 1) (body i s) (by omega), hn, iter_succ', hi1, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    · next hge =>
      have : hi.toNat - i.toNat = 0 := by omega
      rw [this]; rfl

/-- `for i := lo; i < hi; i++ { s = body i s }`. -/
def loop (lo hi : U32) (body : U32 → σ → σ) (s : σ) : σ :=
  forLoop hi body (hi.toNat - lo.toNat) lo s

theorem loop_eq_iter (lo hi : U32) (body : U32 → σ → σ) (s : σ) :
    loop lo hi body s =
      iter (fun k => body (BitVec.ofNat 32 k)) lo.toNat (hi.toNat - lo.toNat) s :=
  forLoop_eq_iter hi body _ lo s (Nat.le_refl _)

end Arith.Mul
