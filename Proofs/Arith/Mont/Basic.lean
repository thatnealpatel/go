import Std

/-! Shared vocabulary for the arithmetic of the Montgomery kernels
(`src/math/big/_gen/kernels/{montmul,montexp,millerrabin}.go`): little-endian
u32 limb vectors and their values, the counted loop, the u32/u64 word facts
behind every three-address statement of the kernels, and the modular
arithmetic on `Nat` that core Lean does not provide.

Everything here is pure arithmetic. Nothing refers to the kernel compiler,
to device memory or to threads. -/
namespace Arith.Mont

abbrev U32 := BitVec 32
abbrev U64 := BitVec 64

/-- A limb vector, least significant limb at index 0. A kernel slot of `n`
    limbs is the restriction to indices `< n`; other indices are irrelevant. -/
abbrev Limbs := Nat → U32

/-- The store `s[k] = v`. -/
def upd (s : Limbs) (k : Nat) (v : U32) : Limbs := fun j => if j = k then v else s j

@[simp] theorem upd_same (s : Limbs) (k : Nat) (v : U32) : upd s k v k = v := by
  simp [upd]

theorem upd_other (s : Limbs) (k j : Nat) (v : U32) (h : j ≠ k) : upd s k v j = s j := by
  simp [upd, h]

/-- Value of the low `n` limbs (the shape of `PtxProof.inputValue`). -/
def val (x : Limbs) : Nat → Nat
  | 0 => 0
  | n+1 => val x n + 2^(32*n) * (x n).toNat

theorem val_succ (x : Limbs) (n : Nat) : val x (n+1) = val x n + 2^(32*n) * (x n).toNat := rfl

/-- `for j := lo; j < lo+cnt; j++ { st = body j st }`. -/
def loop {σ : Type} (body : Nat → σ → σ) (lo : Nat) : Nat → σ → σ
  | 0, st => st
  | cnt+1, st => body (lo + cnt) (loop body lo cnt st)

theorem loop_succ_head {σ : Type} (body : Nat → σ → σ) (lo cnt : Nat) (st : σ) :
    loop body lo (cnt+1) st = loop body (lo+1) cnt (body lo st) := by
  induction cnt with
  | zero => rfl
  | succ c ih =>
    have e : lo + (c + 1) = lo + 1 + c := by omega
    rw [loop, ih, loop, e]

theorem loop_add {σ : Type} (body : Nat → σ → σ) (lo a b : Nat) (st : σ) :
    loop body lo (a + b) st = loop body (lo + a) b (loop body lo a st) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, loop, ih, loop, Nat.add_assoc]

/-! ### Limb vectors -/

theorem pow32_succ (n : Nat) : (2:Nat)^(32*(n+1)) = 2^(32*n) * 2^32 := by
  rw [Nat.mul_succ, Nat.pow_add]

theorem val_lt (x : Limbs) (n : Nat) : val x n < 2^(32*n) := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    have h := (x n).isLt
    have hp : 0 < 2^(32*n) := Nat.two_pow_pos _
    rw [val, pow32_succ]
    have : 2^(32*n) * (x n).toNat ≤ 2^(32*n) * (2^32 - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_sub, Nat.mul_one] at this
    omega

theorem val_congr {x y : Limbs} {n : Nat} (h : ∀ j, j < n → x j = y j) : val x n = val y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [val, val, h n (Nat.lt_succ_self _), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

theorem val_upd_ge (x : Limbs) {n k : Nat} (v : U32) (h : n ≤ k) : val (upd x k v) n = val x n :=
  val_congr (fun j hj => upd_other x k j v (by omega))

/-- Limb vectors of the same length with the same value are equal limb by
    limb: comparing fully reduced numbers is comparing their words. -/
theorem val_inj {x y : Limbs} {n : Nat} (h : val x n = val y n) : ∀ j, j < n → x j = y j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have hx := val_lt x n
    have hy := val_lt y n
    rw [val, val] at h
    have hp : 0 < 2^(32*n) := Nat.two_pow_pos _
    have hq : (x n).toNat = (y n).toNat := by
      have h1 : (val x n + 2^(32*n) * (x n).toNat) / 2^(32*n) = (x n).toNat := by
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, Nat.zero_add]
      have h2 : (val y n + 2^(32*n) * (y n).toNat) / 2^(32*n) = (y n).toNat := by
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hy, Nat.zero_add]
      rw [← h1, ← h2, h]
    have hv : val x n = val y n := by rw [hq] at h; omega
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih hv j hlt
    · exact BitVec.eq_of_toNat_eq hq

theorem val_eq_iff {x y : Limbs} {n : Nat} : val x n = val y n ↔ ∀ j, j < n → x j = y j :=
  ⟨val_inj, val_congr⟩

/-- Limb `i` of an `n`-limb number. -/
theorem val_limb (x : Limbs) {n i : Nat} (h : i < n) :
    val x n / 2^(32*i) % 2^32 = (x i).toNat := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp : 0 < 2^(32*i) := Nat.two_pow_pos _
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i+1), by omega⟩
      have e : (2:Nat)^(32*(i+1+d)) = 2^(32*i) * (2^32 * 2^(32*d)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [val, e, Nat.mul_assoc, Nat.add_mul_div_left _ _ hp, Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
      exact ih hlt
    · rw [val, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (val_lt x i), Nat.zero_add]
      exact Nat.mod_eq_of_lt (x i).isLt

/-- The low `i` limbs of an `n`-limb number are the number modulo `2^(32i)`. -/
theorem val_mod (x : Limbs) {n i : Nat} (h : i ≤ n) : val x n % 2^(32*i) = val x i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · obtain ⟨d, rfl⟩ : ∃ d, n = i + d := ⟨n - i, by omega⟩
      have e : (2:Nat)^(32*(i+d)) = 2^(32*i) * 2^(32*d) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [val_succ, e, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      exact ih (by omega)
    · exact Nat.mod_eq_of_lt (val_lt x _)

/-! ### Words: Go's `uint32`/`uint64` statements as facts about `Nat` -/

/-- `uint64(w)` for a `uint32` `w`. -/
theorem toNat_zext (a : U32) : (a.setWidth 64 : U64).toNat = a.toNat := by
  have := a.isLt
  rw [BitVec.toNat_setWidth]; omega

/-- `uint32(p)` for a `uint64` `p`. -/
theorem toNat_lo (p : U64) : (p.setWidth 32 : U32).toNat = p.toNat % 2^32 := by
  rw [BitVec.toNat_setWidth]

/-- `p >> 32`. -/
theorem toNat_hi (p : U64) : (p >>> (32 : Nat)).toNat = p.toNat / 2^32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem lo_add_hi (p : U64) :
    (p.setWidth 32 : U32).toNat + 2^32 * (p >>> (32 : Nat)).toNat = p.toNat := by
  rw [toNat_lo, toNat_hi]; omega

theorem hi_lt (p : U64) : (p >>> (32 : Nat)).toNat < 2^32 := by
  have := p.isLt
  rw [toNat_hi]; omega

theorem u32_mul_le (a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
    a * b ≤ (2^32 - 1) * (2^32 - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

/-- The multiply-accumulate statement group
    `pr = uint64(a); pr = pr * bw; pr = pr + uint64(s); pr = pr + c`
    never wraps: `(2^32-1)^2 + 2(2^32-1) = 2^64-1`. -/
theorem mac_nowrap (a s : U32) (bw c : U64) (hb : bw.toNat < 2^32) (hc : c.toNat < 2^32) :
    a.toNat * bw.toNat + s.toNat + c.toNat < 2^64 ∧
    (a.setWidth 64 * bw + s.setWidth 64 + c).toNat =
      a.toNat * bw.toNat + s.toNat + c.toNat := by
  have ha := a.isLt
  have hs := s.isLt
  have h := u32_mul_le a.toNat bw.toNat ha hb
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, toNat_zext, toNat_zext]
  generalize a.toNat * bw.toNat = p at *
  omega

/-- The same group without the carry: `pr = uint64(a) * uw + uint64(s)`. -/
theorem mac0_nowrap (a s : U32) (uw : U64) (hu : uw.toNat < 2^32) :
    a.toNat * uw.toNat + s.toNat < 2^64 ∧
    (a.setWidth 64 * uw + s.setWidth 64).toNat = a.toNat * uw.toNat + s.toNat := by
  have ha := a.isLt
  have hs := s.isLt
  have h := u32_mul_le a.toNat uw.toNat ha hu
  rw [BitVec.toNat_add, BitVec.toNat_mul, toNat_zext, toNat_zext]
  generalize a.toNat * uw.toNat = p at *
  omega

/-- `t = uint64(w) + c` with `c < 2^32` does not wrap and is below `2^33`. -/
theorem addc_nowrap (w : U32) (c : U64) (hc : c.toNat < 2^32) :
    (w.setWidth 64 + c).toNat = w.toNat + c.toNat := by
  have hw := w.isLt
  rw [BitVec.toNat_add, toNat_zext]; omega

/-- One limb of the subtraction with borrow
    `t = uint64(x) - uint64(y); t = t - br; br = t >> 63; w = uint32(t)`. -/
theorem sub_word (x y : U32) (br : U64) (hbr : br.toNat ≤ 1) :
    let t : U64 := x.setWidth 64 - y.setWidth 64 - br
    (t.setWidth 32 : U32).toNat + y.toNat + br.toNat =
        x.toNat + 2^32 * (t >>> (63 : Nat)).toNat ∧
      (t >>> (63 : Nat)).toNat ≤ 1 := by
  have hx := x.isLt
  have hy := y.isLt
  intro t
  have ht : t.toNat = (2^64 - br.toNat + (2^64 - y.toNat + x.toNat) % 2^64) % 2^64 := by
    show (x.setWidth 64 - y.setWidth 64 - br).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_zext, toNat_zext]
  rw [toNat_lo, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ht]
  omega

/-- With `m0·mp ≡ -1 (mod 2^32)`, the word `u = w * mp` clears the low word of
    `m0·u + w`. -/
theorem red_low_zero (w m0 mp : U32) (hinv : m0.toNat * mp.toNat % 2^32 = 2^32 - 1) :
    (m0.toNat * (w * mp).toNat + w.toNat) % 2^32 = 0 := by
  rw [BitVec.toNat_mul, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have e : m0.toNat * (w.toNat * mp.toNat) + w.toNat = w.toNat * (m0.toNat * mp.toNat + 1) := by
    grind
  rw [e, Nat.mul_mod, Nat.add_mod, hinv]
  simp

/-! ### Modular arithmetic on `Nat` -/

theorem mod_mul_congr_left {a b m : Nat} (c : Nat) (h : a % m = b % m) :
    a * c % m = b * c % m := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

theorem mod_mul_congr_right {a b m : Nat} (c : Nat) (h : a % m = b % m) :
    c * a % m = c * b % m := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

theorem mod_pow_congr {a b m : Nat} (k : Nat) (h : a % m = b % m) : a^k % m = b^k % m := by
  rw [Nat.pow_mod, h, ← Nat.pow_mod]

/-- Multiplying by a unit that is `1` modulo `m`. -/
theorem mul_one_mod {m i : Nat} (c : Nat) (h : i % m = 1 % m) : c * i % m = c % m := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod, Nat.mul_one]

/-- Cancellation of an invertible factor. -/
theorem mod_cancel {m r ri a b : Nat} (hinv : r * ri % m = 1 % m) (h : a * r % m = b * r % m) :
    a % m = b % m := by
  have e1 : a * r * ri = a * (r * ri) := Nat.mul_assoc _ _ _
  have e2 : b * r * ri = b * (r * ri) := Nat.mul_assoc _ _ _
  rw [← mul_one_mod a hinv, ← mul_one_mod b hinv, ← e1, ← e2]
  exact mod_mul_congr_left ri h

/-- The inverse of `2^k` modulo an odd `m` is `((m+1)/2)^k`. -/
def invPow2 (m k : Nat) : Nat := ((m + 1) / 2)^k

theorem pow2_mul_invPow2 {m : Nat} (odd : m % 2 = 1) (k : Nat) :
    2^k * invPow2 m k % m = 1 % m := by
  have h2 : 2 * ((m + 1) / 2) = m + 1 := by omega
  rw [invPow2, ← Nat.mul_pow, h2, Nat.pow_mod, Nat.add_mod_left, ← Nat.pow_mod, Nat.one_pow]

end Arith.Mont
