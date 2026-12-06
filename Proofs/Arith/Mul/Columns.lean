import Proofs.Arith.Mul.Basic

/-! Columns of the schoolbook product, as natural numbers.

Column `c` of `x·y` (`x` of `nx` limbs, `y` of `ny` limbs) is
`Σ x_i·y_(c-i)` over `{ i | i < nx ∧ i ≤ c ∧ c - i < ny }`. This file shows
that this index set is the loop range of `MulCols`, bounds the column, and
proves `Σ_c column(c)·2^(32c) = value x · value y`. -/
namespace Arith.Mul

/-- A sum restricted to `lo ≤ i < hi` is the sum over that range. -/
theorem sum_range {n lo hi : Nat} (F : Nat → Nat) (hhi : hi ≤ n) :
    sum n (fun i => if lo ≤ i ∧ i < hi then F i else 0) =
      sum (hi - lo) (fun k => F (lo + k)) := by
  by_cases h : lo ≤ hi
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_extend hhi (fun i h1 h2 => ite_eq_right (by omega)), sum_add,
      sum_eq_zero (fun i hi => ite_eq_right (by omega)), Nat.zero_add, Nat.add_sub_cancel_left]
    exact sum_congr (fun k hk => ite_eq_left (by omega))
  · have h0 : hi - lo = 0 := by omega
    rw [h0, sum_zero]
    exact sum_eq_zero (fun i _ => ite_eq_right (by omega))

/-- Column `c` of the schoolbook product of `x` (`nx` limbs) and `y` (`ny` limbs). -/
def colSum (x y : Buf) (nx ny c : Nat) : Nat :=
  sum nx (fun i => if i ≤ c ∧ c - i < ny then (x i).toNat * (y (c - i)).toNat else 0)

/-- The range `lo ≤ i < hi` with `lo = max(0, c-ny+1)` and `hi = min(c+1, nx)`
    is exactly the index set of column `c`. No condition on `nx`, `ny`, `c`. -/
theorem range_iff (nx ny c i : Nat) :
    (c + 1 - ny ≤ i ∧ i < min (c + 1) nx) ↔ (i < nx ∧ c - i < ny ∧ i ≤ c) := by
  omega

/-- The range has at most `min(nx, ny)` elements. -/
theorem range_count_le (nx ny c : Nat) : min (c + 1) nx - (c + 1 - ny) ≤ min nx ny := by
  omega

/-- The column as the sum over the loop range, in loop order. -/
theorem colSum_eq_range (x y : Buf) (nx ny c : Nat) :
    colSum x y nx ny c = sum (min (c + 1) nx - (c + 1 - ny))
      (fun k => (x (c + 1 - ny + k)).toNat * (y (c - (c + 1 - ny + k))).toNat) := by
  rw [← sum_range (n := nx) (fun i => (x i).toNat * (y (c - i)).toNat) (Nat.min_le_right _ _)]
  refine sum_congr (fun i hi => ?_)
  by_cases h : i ≤ c ∧ c - i < ny
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- A column is at most `min(nx, ny)·(2^32-1)^2`. -/
theorem colSum_le (x y : Buf) (nx ny c : Nat) :
    colSum x y nx ny c ≤ min nx ny * (4294967295 * 4294967295) := by
  rw [colSum_eq_range]
  exact Nat.le_trans (sum_le (fun k _ => mul_le _ _))
    (Nat.mul_le_mul_right _ (range_count_le nx ny c))

/-- A column fits in 96 bits when one operand has at most `2^32` limbs. -/
theorem colSum_lt (x y : Buf) (nx ny c : Nat) (h : min nx ny ≤ 2^32) :
    colSum x y nx ny c < 2^96 := by
  have h1 := colSum_le x y nx ny c
  have h2 := Nat.mul_le_mul_right (4294967295 * 4294967295) h
  omega

theorem colSum_succ (x y : Buf) (nx ny c : Nat) :
    colSum x y (nx+1) ny c = colSum x y nx ny c +
      (if nx ≤ c ∧ c - nx < ny then (x nx).toNat * (y (c - nx)).toNat else 0) := rfl

/-- The weighted columns below any `N ≥ nx+ny-1` add up to the product. -/
theorem colSum_weighted (x y : Buf) (nx ny N : Nat) (h : nx + ny ≤ N + 1) :
    sum N (fun c => colSum x y nx ny c * 2^(32*c)) = value x nx * value y ny := by
  induction nx with
  | zero =>
    rw [value, Nat.zero_mul]
    exact sum_eq_zero (fun c _ => by rw [colSum, sum_zero, Nat.zero_mul])
  | succ nx ih =>
    have hterm : ∀ c, colSum x y (nx+1) ny c * 2^(32*c) =
        colSum x y nx ny c * 2^(32*c) +
          (if nx ≤ c ∧ c < nx + ny then (x nx).toNat * (y (c - nx)).toNat * 2^(32*c) else 0) := by
      intro c
      rw [colSum_succ, Nat.add_mul]
      congr 1
      by_cases hc : nx ≤ c ∧ c - nx < ny
      · rw [ite_eq_left hc, ite_eq_left (by omega)]
      · rw [ite_eq_right hc, ite_eq_right (by omega), Nat.zero_mul]
    rw [sum_congr (fun c _ => hterm c), sum_add_fun, ih (by omega),
      sum_range (n := N) (lo := nx) (hi := nx + ny)
        (fun c => (x nx).toNat * (y (c - nx)).toNat * 2^(32*c)) (by omega),
      Nat.add_sub_cancel_left, value_succ, Nat.add_mul, value_eq_sum y ny]
    congr 1
    rw [← sum_mul_left]
    refine sum_congr (fun k _ => ?_)
    rw [Nat.add_sub_cancel_left, Nat.mul_add, Nat.pow_add]
    ac_rfl

/-- Columns and product: `Σ_{c < nx+ny-1} column(c)·2^(32c) = value x · value y`. -/
theorem colSum_product (x y : Buf) (nx ny : Nat) :
    sum (nx + ny - 1) (fun c => colSum x y nx ny c * 2^(32*c)) = value x nx * value y ny :=
  colSum_weighted x y nx ny _ (by omega)

/-- A product of `nx` and `ny` limbs fits in `nx+ny` limbs. -/
theorem product_lt (x y : Buf) (nx ny : Nat) :
    value x nx * value y ny < 2^(32*(nx + ny)) := by
  rw [Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul'' (value_lt x nx) (value_lt y ny)

end Arith.Mul
