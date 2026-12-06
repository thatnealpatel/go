import Proofs.Arith.Mul.Columns

/-! Arithmetic model of one thread of `MulCols`
(`src/math/big/_gen/kernels/mulcols.go`) and its value theorem.

`thread` is the kernel body, statement by statement, as a function on the
output buffer: `uint32`/`uint64` variables are `BitVec 32`/`BitVec 64` with
Go's wrapping operations, `uint64(a)`/`uint32(a)` are `setWidth`, a buffer
is a function of the cell index, and the `for` statement is `loop`
(`Basic.lean`). Go's bounds checks are not part of this model; the index
theorems below state where every access lands. -/
namespace Arith.Mul.MulCols

/-- `lo` after `if tx >= ny { lo = tx - ny; lo = lo + 1 }` (initially 0). -/
def lo (tx ny : U32) : U32 := if ny.toNat ≤ tx.toNat then tx - ny + 1 else 0

/-- `hi` after `hi = nx; if tx < nx { hi = tx + 1 }`. -/
def hi (tx nx : U32) : U32 := if tx.toNat < nx.toNat then tx + 1 else nx

/-- One iteration of the loop at counter `i` on the accumulators `(a0, a1)`,
    with `xb = ty*nx` and `yb = ty*ny + tx`. -/
def body (x y : Buf) (xb yb : U32) (i : U32) (a : U64 × U64) : U64 × U64 :=
  let xi := xb + i
  let yi := yb - i
  let xv := x xi.toNat
  let yv := y yi.toNat
  let p : U64 := xv.setWidth 64
  let q : U64 := yv.setWidth 64
  let p := p * q
  let q := p &&& 4294967295
  let a0 := a.1 + q
  let q := p >>> (32 : Nat)
  let a1 := a.2 + q
  (a0, a1)

/-- The accumulators after the loop. -/
def acc (tx ty : U32) (x y : Buf) (nx ny : U32) : U64 × U64 :=
  loop (lo tx ny) (hi tx nx) (body x y (ty * nx) (ty * ny + tx)) (0, 0)

/-- The three words stored after the loop, from the accumulators. -/
def words (a : U64 × U64) : U32 × U32 × U32 :=
  let w0 : U32 := a.1.setWidth 32
  let q := a.1 >>> (32 : Nat)
  let a1 := a.2 + q
  let w1 : U32 := a1.setWidth 32
  let a1 := a1 >>> (32 : Nat)
  let w2 : U32 := a1.setWidth 32
  (w0, w1, w2)

/-- `zi` at the first store: `zi = ty * nc; zi = zi + tx; zi = zi * 3`. -/
def zi (tx ty nx ny : U32) : U32 := (ty * (nx + ny - 1) + tx) * 3

/-- The body of `MulCols` for thread `(tx, ty)`: the output buffer `z` after
    the thread, given the operand buffers `x` and `y`. -/
def thread (tx ty : U32) (z x y : Buf) (nx ny jobs : U32) : Buf :=
  let nc := nx + ny
  let nc := nc - 1
  if ty.toNat < jobs.toNat then
    if tx.toNat < nc.toNat then
      let lo : U32 := if ny.toNat ≤ tx.toNat then tx - ny + 1 else 0
      let hi : U32 := if tx.toNat < nx.toNat then tx + 1 else nx
      let xb := ty * nx
      let yb := ty * ny
      let yb := yb + tx
      let a := loop lo hi (body x y xb yb) ((0 : U64), (0 : U64))
      let a0 := a.1
      let a1 := a.2
      let zi := ty * nc
      let zi := zi + tx
      let zi := zi * 3
      let w : U32 := a0.setWidth 32
      let z := store z zi.toNat w
      let q := a0 >>> (32 : Nat)
      let a1 := a1 + q
      let w : U32 := a1.setWidth 32
      let zi := zi + 1
      let z := store z zi.toNat w
      let a1 := a1 >>> (32 : Nat)
      let w : U32 := a1.setWidth 32
      let zi := zi + 1
      store z zi.toNat w
    else z
  else z

/-- A thread outside the work (`ty ≥ jobs` or `tx ≥ nc`) stores nothing. -/
theorem thread_idle (tx ty : U32) (z x y : Buf) (nx ny jobs : U32)
    (h : ¬ (ty.toNat < jobs.toNat ∧ tx.toNat < (nx + ny - 1).toNat)) :
    thread tx ty z x y nx ny jobs = z := by
  unfold thread
  by_cases h1 : ty.toNat < jobs.toNat
  · have h2 : ¬ tx.toNat < (nx + ny - 1).toNat := fun h2 => h ⟨h1, h2⟩
    simp only [h1, h2, ite_true, ite_false]
  · simp only [h1, ite_false]

/-- A working thread stores `words acc` at `zi`, `zi+1`, `zi+2`. -/
theorem thread_active (tx ty : U32) (z x y : Buf) (nx ny jobs : U32)
    (h1 : ty.toNat < jobs.toNat) (h2 : tx.toNat < (nx + ny - 1).toNat) :
    thread tx ty z x y nx ny jobs =
      store (store (store z (zi tx ty nx ny).toNat (words (acc tx ty x y nx ny)).1)
        (zi tx ty nx ny + 1).toNat (words (acc tx ty x y nx ny)).2.1)
        (zi tx ty nx ny + 1 + 1).toNat (words (acc tx ty x y nx ny)).2.2 := by
  unfold thread
  simp only [h1, h2, ite_true]
  rfl

/-! ### The index range -/

/-- `lo = max(0, tx-ny+1)` exactly when that value is below `2^32`, that is
    unless `ny = 0` and `tx = 2^32-1` (then `lo + 1` wraps to 0). The
    hypothesis holds if `ny ≥ 1`, and for every thread that passes the
    guard `tx < nc`. -/
theorem lo_toNat (tx ny : U32) (h : tx.toNat + 1 - ny.toNat < 2^32) :
    (lo tx ny).toNat = tx.toNat + 1 - ny.toNat := by
  have := tx.isLt
  have := ny.isLt
  have h1 : (1 : U32).toNat = 1 := rfl
  unfold lo
  split
  · simp only [BitVec.toNat_add, BitVec.toNat_sub, h1]
    omega
  · show 0 = _
    omega

/-- The excluded case: with `ny = 0` and `tx = 2^32-1`, `lo` wraps to 0.
    No working thread is in this case (`tx < nc ≤ 2^32-1`). -/
theorem lo_wraps : lo 0xffffffff 0 = 0 := by decide

/-- `hi = min(tx+1, nx)`; the increment does not wrap. -/
theorem hi_toNat (tx nx : U32) : (hi tx nx).toNat = min (tx.toNat + 1) nx.toNat := by
  have := tx.isLt
  have := nx.isLt
  have h1 : (1 : U32).toNat = 1 := rfl
  unfold hi
  split
  · simp only [BitVec.toNat_add, h1]
    omega
  · omega

/-- The counters of the loop are exactly the indices of column `tx`:
    `lo ≤ i < hi ↔ i < nx ∧ tx - i < ny ∧ i ≤ tx`. The hypothesis is the
    one of `lo_toNat`; nothing is assumed about `nx`. -/
theorem loop_range (tx nx ny : U32) (i : Nat) (h : tx.toNat + 1 - ny.toNat < 2^32) :
    ((lo tx ny).toNat ≤ i ∧ i < (hi tx nx).toNat) ↔
      (i < nx.toNat ∧ tx.toNat - i < ny.toNat ∧ i ≤ tx.toNat) := by
  rw [lo_toNat tx ny h, hi_toNat]
  exact range_iff _ _ _ _

/-- The loop runs at most `min(nx, ny)` times, hence fewer than `2^32`. -/
theorem loop_count (tx nx ny : U32) (h : tx.toNat + 1 - ny.toNat < 2^32) :
    (hi tx nx).toNat - (lo tx ny).toNat ≤ min nx.toNat ny.toNat := by
  rw [lo_toNat tx ny h, hi_toNat]
  exact range_count_le _ _ _

/-! ### Indices -/

/-- `nc = nx + ny - 1` is exact when `1 ≤ nx + ny ≤ 2^32` (the sum `nx + ny`
    itself may wrap to 0). -/
theorem nc_toNat (nx ny : U32) (h1 : 1 ≤ nx.toNat + ny.toNat)
    (hnc : nx.toNat + ny.toNat ≤ 2^32) :
    (nx + ny - 1).toNat = nx.toNat + ny.toNat - 1 := by
  bv_omega

/-- `xi = xb + i` is cell `ty*nx + i` when that index is below `2^32`. -/
theorem xi_toNat (ty nx : U32) (i : Nat) (h : ty.toNat * nx.toNat + i < 2^32) :
    (ty * nx + BitVec.ofNat 32 i).toNat = ty.toNat * nx.toNat + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- `yi = yb - i` is cell `ty*ny + (tx - i)` when that index is below `2^32`,
    whether or not `yb = ty*ny + tx` wrapped. -/
theorem yi_toNat (tx ty ny : U32) (i : Nat) (hi : i ≤ tx.toNat)
    (h : ty.toNat * ny.toNat + (tx.toNat - i) < 2^32) :
    (ty * ny + tx - BitVec.ofNat 32 i).toNat = ty.toNat * ny.toNat + (tx.toNat - i) := by
  have := tx.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The three stores go to cells `3*(ty*nc + tx) + {0, 1, 2}` when the last
    of these indices is below `2^32`. -/
theorem zi_toNat (tx ty nx ny : U32) (h1 : 1 ≤ nx.toNat + ny.toNat)
    (hnc : nx.toNat + ny.toNat ≤ 2^32)
    (hz : 3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + 2 < 2^32) :
    (zi tx ty nx ny).toNat = 3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) ∧
    (zi tx ty nx ny + 1).toNat = 3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + 1 ∧
    (zi tx ty nx ny + 1 + 1).toNat =
      3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + 2 := by
  have hn := nc_toNat nx ny h1 hnc
  have e1 : (1 : U32).toNat = 1 := rfl
  have e3 : (3 : U32).toNat = 3 := rfl
  unfold zi
  simp only [BitVec.toNat_add, BitVec.toNat_mul, hn, e1, e3]
  omega

/-! ### The accumulators -/

/-- The product added at counter `i`. -/
def term (x y : Buf) (xb yb i : U32) : Nat :=
  (x (xb + i).toNat).toNat * (y (yb - i).toNat).toNat

theorem term_le (x y : Buf) (xb yb i : U32) : term x y xb yb i ≤ 4294967295 * 4294967295 :=
  mul_le _ _

/-- One iteration: `p` is the exact product, and while each accumulator is
    at most `2^64 - 2^32` neither `a0 + q` nor `a1 + q` wraps. -/
theorem body_toNat (x y : Buf) (xb yb i : U32) (a : U64 × U64)
    (h0 : a.1.toNat + 2^32 ≤ 2^64) (h1 : a.2.toNat + 2^32 ≤ 2^64) :
    (body x y xb yb i a).1.toNat = a.1.toNat + term x y xb yb i % 2^32 ∧
    (body x y xb yb i a).2.toNat = a.2.toNat + term x y xb yb i / 2^32 := by
  have hp := mul_toNat (x (xb + i).toNat) (y (yb - i).toNat)
  have hle := term_le x y xb yb i
  constructor
  · show (a.1 + (((x (xb + i).toNat).setWidth 64 * (y (yb - i).toNat).setWidth 64)
      &&& 4294967295)).toNat = _
    rw [BitVec.toNat_add, lo32_toNat, hp]
    unfold term
    omega
  · show (a.2 + (((x (xb + i).toNat).setWidth 64 * (y (yb - i).toNat).setWidth 64)
      >>> (32 : Nat))).toNat = _
    rw [BitVec.toNat_add, hi32_toNat, hp]
    unfold term at hle ⊢
    omega

/-- Loop invariant. After `k ≤ 2^32` iterations from zero, `a0` is the sum
    of the low halves and `a1` the sum of the high halves of the products,
    as natural numbers: no accumulator addition has wrapped, since
    `a0 ≤ k·(2^32-1)` and `a1 ≤ k·(2^32-2)`. -/
theorem acc_inv (x y : Buf) (xb yb : U32) (lo n : Nat) (hn : n ≤ 2^32) :
    let a := iter (fun k => body x y xb yb (BitVec.ofNat 32 k)) lo n (0, 0)
    a.1.toNat = sum n (fun k => term x y xb yb (BitVec.ofNat 32 (lo + k)) % 2^32) ∧
    a.2.toNat = sum n (fun k => term x y xb yb (BitVec.ofNat 32 (lo + k)) / 2^32) ∧
    a.1.toNat ≤ n * 4294967295 ∧ a.2.toNat ≤ n * 4294967294 := by
  refine iter_induct
    (fun k (a : U64 × U64) =>
      a.1.toNat = sum k (fun k => term x y xb yb (BitVec.ofNat 32 (lo + k)) % 2^32) ∧
      a.2.toNat = sum k (fun k => term x y xb yb (BitVec.ofNat 32 (lo + k)) / 2^32) ∧
      a.1.toNat ≤ k * 4294967295 ∧ a.2.toNat ≤ k * 4294967294)
    ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩ ?_
  intro k a hk ⟨e0, e1, b0, b1⟩
  have hle := term_le x y xb yb (BitVec.ofNat 32 (lo + k))
  obtain ⟨s0, s1⟩ := body_toNat x y xb yb (BitVec.ofNat 32 (lo + k)) a (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [s0, sum_succ, e0]
  · rw [s1, sum_succ, e1]
  · rw [s0]; omega
  · rw [s1]; omega

/-- With no wraparound the accumulators hold the sum of the products:
    `a0 + 2^32·a1 = Σ p`. -/
theorem acc_sum (x y : Buf) (xb yb : U32) (lo n : Nat) (hn : n ≤ 2^32) :
    let a := iter (fun k => body x y xb yb (BitVec.ofNat 32 k)) lo n (0, 0)
    a.1.toNat + 2^32 * a.2.toNat =
      sum n (fun k => term x y xb yb (BitVec.ofNat 32 (lo + k))) := by
  obtain ⟨e0, e1, _, _⟩ := acc_inv x y xb yb lo n hn
  simp only [e0, e1]
  rw [← sum_mul_left, ← sum_add_fun]
  exact sum_congr (fun k _ => Nat.mod_add_div _ _)

/-! ### The stored words -/

/-- The three stored words are the 96-bit value `a0 + 2^32·a1`, provided the
    one addition `a1 + (a0 >> 32)` does not wrap. -/
theorem words_value (a : U64 × U64) (h : a.2.toNat + a.1.toNat / 2^32 < 2^64) :
    (words a).1.toNat + 2^32 * (words a).2.1.toNat + 2^64 * (words a).2.2.toNat =
      a.1.toNat + 2^32 * a.2.toNat := by
  have e0 : (words a).1.toNat = a.1.toNat % 2^32 := narrow_toNat _
  have ea : (a.2 + (a.1 >>> (32 : Nat))).toNat = a.2.toNat + a.1.toNat / 2^32 := by
    rw [BitVec.toNat_add, hi32_toNat]; exact Nat.mod_eq_of_lt h
  have e1 : (words a).2.1.toNat = (a.2.toNat + a.1.toNat / 2^32) % 2^32 := by
    show ((a.2 + (a.1 >>> (32 : Nat))).setWidth 32 : U32).toNat = _
    rw [narrow_toNat, ea]
  have e2 : (words a).2.2.toNat = (a.2.toNat + a.1.toNat / 2^32) / 2^32 % 2^32 := by
    show (((a.2 + (a.1 >>> (32 : Nat))) >>> (32 : Nat)).setWidth 32 : U32).toNat = _
    rw [narrow_toNat, hi32_toNat, ea]
  rw [e0, e1, e2]
  omega

/-! ### The thread -/

/-- Where the loop reads. For every counter `i` of the loop (`lo ≤ i < hi`),
    `x[xi]` is limb `i` of operand `ty` of `x` and `y[yi]` is limb `tx - i`
    of operand `ty` of `y`, provided the cells of these two operands have
    indices below `2^32`. `yb = ty*ny + tx` is allowed to wrap. -/
theorem loop_cells (tx ty nx ny : U32) (i : Nat)
    (hlo : tx.toNat + 1 - ny.toNat < 2^32)
    (hx : ty.toNat * nx.toNat + nx.toNat ≤ 2^32)
    (hy : ty.toNat * ny.toNat + ny.toNat ≤ 2^32)
    (h1 : (lo tx ny).toNat ≤ i) (h2 : i < (hi tx nx).toNat) :
    (ty * nx + BitVec.ofNat 32 i).toNat = ty.toNat * nx.toNat + i ∧ i < nx.toNat ∧
    (ty * ny + tx - BitVec.ofNat 32 i).toNat = ty.toNat * ny.toNat + (tx.toNat - i) ∧
    tx.toNat - i < ny.toNat ∧ i ≤ tx.toNat := by
  obtain ⟨a, b, c⟩ := (loop_range tx nx ny i hlo).mp ⟨h1, h2⟩
  exact ⟨xi_toNat ty nx i (by omega), a, yi_toNat tx ty ny i c (by omega), b, c⟩

/-- The accumulators after the loop hold column `tx` of the product of
    operand `ty` of `x` and of `y`, split as `a0 + 2^32·a1`, and the final
    addition `a1 + (a0 >> 32)` cannot wrap. -/
theorem acc_value (tx ty : U32) (x y : Buf) (nx ny : U32)
    (hlo : tx.toNat + 1 - ny.toNat < 2^32)
    (hx : ty.toNat * nx.toNat + nx.toNat ≤ 2^32)
    (hy : ty.toNat * ny.toNat + ny.toNat ≤ 2^32) :
    (acc tx ty x y nx ny).1.toNat + 2^32 * (acc tx ty x y nx ny).2.toNat =
      colSum (job x ty.toNat nx.toNat) (job y ty.toNat ny.toNat) nx.toNat ny.toNat tx.toNat ∧
    (acc tx ty x y nx ny).2.toNat + (acc tx ty x y nx ny).1.toNat / 2^32 < 2^64 := by
  have hn : (hi tx nx).toNat - (lo tx ny).toNat ≤ 2^32 := by
    have := loop_count tx nx ny hlo
    have := nx.isLt
    omega
  have hs := acc_sum x y (ty * nx) (ty * ny + tx) (lo tx ny).toNat _ hn
  obtain ⟨_, _, b0, b1⟩ := acc_inv x y (ty * nx) (ty * ny + tx) (lo tx ny).toNat _ hn
  unfold acc
  rw [loop_eq_iter]
  refine ⟨?_, by omega⟩
  rw [hs, colSum_eq_range]
  have el := lo_toNat tx ny hlo
  have eh := hi_toNat tx nx
  rw [← el, ← eh]
  refine sum_congr (fun k hk => ?_)
  obtain ⟨e1, _, e2, _, _⟩ := loop_cells tx ty nx ny ((lo tx ny).toNat + k) hlo hx hy
    (Nat.le_add_right _ _) (by omega)
  unfold term job
  rw [e1, e2]

/-- The three words computed by a thread are the 96-bit column:
    `w0 + 2^32·w1 + 2^64·w2 = Σ x_i·y_(tx-i)`, exactly. -/
theorem words_acc (tx ty : U32) (x y : Buf) (nx ny : U32)
    (hlo : tx.toNat + 1 - ny.toNat < 2^32)
    (hx : ty.toNat * nx.toNat + nx.toNat ≤ 2^32)
    (hy : ty.toNat * ny.toNat + ny.toNat ≤ 2^32) :
    (words (acc tx ty x y nx ny)).1.toNat + 2^32 * (words (acc tx ty x y nx ny)).2.1.toNat +
        2^64 * (words (acc tx ty x y nx ny)).2.2.toNat =
      colSum (job x ty.toNat nx.toNat) (job y ty.toNat ny.toNat) nx.toNat ny.toNat tx.toNat := by
  obtain ⟨hv, hw⟩ := acc_value tx ty x y nx ny hlo hx hy
  rw [words_value _ hw, hv]

/-- **MulCols, one thread.** For a working thread (`ty < jobs`,
    `tx < nx+ny-1`) the three cells `z[3*(ty*nc+tx) + {0,1,2}]` after the
    thread are the little-endian 96-bit column `tx` of the product of
    operand `ty` of `x` and operand `ty` of `y`, exactly; they are
    `words acc`, which does not depend on `z`; and no other cell of `z`
    changes. -/
theorem thread_spec (tx ty : U32) (z x y : Buf) (nx ny jobs : U32)
    (hnc : nx.toNat + ny.toNat ≤ 2^32)
    (hty : ty.toNat < jobs.toNat) (htx : tx.toNat < nx.toNat + ny.toNat - 1)
    (hx : ty.toNat * nx.toNat + nx.toNat ≤ 2^32)
    (hy : ty.toNat * ny.toNat + ny.toNat ≤ 2^32)
    (hz : 3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + 2 < 2^32) :
    let z' := thread tx ty z x y nx ny jobs
    let b := 3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat)
    (z' b).toNat + 2^32 * (z' (b + 1)).toNat + 2^64 * (z' (b + 2)).toNat =
      colSum (job x ty.toNat nx.toNat) (job y ty.toNat ny.toNat) nx.toNat ny.toNat tx.toNat ∧
    (z' b = (words (acc tx ty x y nx ny)).1 ∧ z' (b + 1) = (words (acc tx ty x y nx ny)).2.1 ∧
      z' (b + 2) = (words (acc tx ty x y nx ny)).2.2) ∧
    (∀ k, k ≠ b → k ≠ b + 1 → k ≠ b + 2 → z' k = z k) := by
  have h1 : 1 ≤ nx.toNat + ny.toNat := by omega
  have hn := nc_toNat nx ny h1 hnc
  obtain ⟨z0, z1, z2⟩ := zi_toNat tx ty nx ny h1 hnc hz
  obtain ⟨hv, hw⟩ := acc_value tx ty x y nx ny (by omega) hx hy
  have hwv := words_value (acc tx ty x y nx ny) hw
  intro z' b
  have ez : z' = _ := thread_active tx ty z x y nx ny jobs hty (by rw [hn]; exact htx)
  rw [z0, z1, z2] at ez
  have c0 : z' b = (words (acc tx ty x y nx ny)).1 := by
    rw [ez, store_other _ _ _ (by omega), store_other _ _ _ (by omega), store_same]
  have c1 : z' (b + 1) = (words (acc tx ty x y nx ny)).2.1 := by
    rw [ez, store_other _ _ _ (by omega), store_same]
  have c2 : z' (b + 2) = (words (acc tx ty x y nx ny)).2.2 := by
    rw [ez, store_same]
  refine ⟨?_, ⟨c0, c1, c2⟩, ?_⟩
  · rw [c0, c1, c2, hwv, hv]
  · intro k k0 k1 k2
    rw [ez, store_other _ _ _ k2, store_other _ _ _ k1, store_other _ _ _ k0]

/-- A column of the product, hence the stored value, is below `2^96`. -/
theorem column_lt (x y : Buf) (nx ny : U32) (c : Nat) :
    colSum x y nx.toNat ny.toNat c < 2^96 :=
  colSum_lt x y _ _ c (by have := nx.isLt; omega)

/-! ### The launch contract -/

/-- Different working threads store to different cells: the cell index
    `3*(ty*nc + tx) + r` (`tx < nc`, `r < 3`) determines `ty`, `tx`, `r`. -/
theorem cells_disjoint {nc ty tx r ty' tx' r' : Nat} (h : tx < nc) (h' : tx' < nc)
    (hr : r < 3) (hr' : r' < 3) (e : 3 * (ty * nc + tx) + r = 3 * (ty' * nc + tx') + r') :
    ty = ty' ∧ tx = tx' ∧ r = r' := by
  obtain ⟨a, b⟩ := index_inj h h' (show ty * nc + tx = ty' * nc + tx' by omega)
  exact ⟨a, b, by omega⟩

/-- The contract documented in `mulcols_test.go` (buffers `x`, `y`, `z` of
    `lx ≥ jobs*nx`, `ly ≥ jobs*ny` and `lz ≥ 3*jobs*nc` cells, `lz ≤ 2^32`)
    gives the hypotheses of `thread_spec` for every working thread, and
    places the cells the thread uses inside the buffers. The bounds
    `lx, ly < 2^32` of the documented contract are not needed. -/
theorem contract (tx ty nx ny jobs : U32) (lx ly lz : Nat)
    (hLx : jobs.toNat * nx.toNat ≤ lx) (hLy : jobs.toNat * ny.toNat ≤ ly)
    (hLz : 3 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) ≤ lz) (bz : lz ≤ 2^32)
    (hty : ty.toNat < jobs.toNat) (htx : tx.toNat < nx.toNat + ny.toNat - 1) :
    nx.toNat + ny.toNat ≤ 2^32 ∧
    (ty.toNat * nx.toNat + nx.toNat ≤ lx ∧ ty.toNat * nx.toNat + nx.toNat ≤ 2^32) ∧
    (ty.toNat * ny.toNat + ny.toNat ≤ ly ∧ ty.toNat * ny.toNat + ny.toNat ≤ 2^32) ∧
    3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + 2 < lz := by
  have e : ∀ n : Nat, ty.toNat * n + n ≤ jobs.toNat * n := fun n => by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hty)
    rwa [Nat.succ_mul] at this
  have g : ∀ n : Nat, n ≤ nx.toNat + ny.toNat - 1 + 1 →
      jobs.toNat * n ≤ 2 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) := fun n hn => by
    have a := Nat.mul_le_mul_left jobs.toNat hn
    rw [Nat.mul_succ] at a
    have b := Nat.le_mul_of_pos_right jobs.toNat (show 0 < nx.toNat + ny.toNat - 1 by omega)
    omega
  have hx := e nx.toNat
  have hy := e ny.toNat
  have hc := e (nx.toNat + ny.toNat - 1)
  have gx := g nx.toNat (by omega)
  have gy := g ny.toNat (by omega)
  have hj : nx.toNat + ny.toNat - 1 ≤ jobs.toNat * (nx.toNat + ny.toNat - 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩

/-- **MulCols, bounds.** Under the documented contract (buffer lengths
    `lx ≥ jobs*nx`, `ly ≥ jobs*ny`, `lz ≥ 3*jobs*nc`, `lz ≤ 2^32`) every
    index a working thread uses is in bounds: the two loads of each loop
    iteration and the three stores. -/
theorem in_bounds (tx ty nx ny jobs : U32) (lx ly lz : Nat)
    (hLx : jobs.toNat * nx.toNat ≤ lx) (hLy : jobs.toNat * ny.toNat ≤ ly)
    (hLz : 3 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) ≤ lz) (bz : lz ≤ 2^32)
    (hty : ty.toNat < jobs.toNat) (htx : tx.toNat < nx.toNat + ny.toNat - 1) :
    (∀ i, (lo tx ny).toNat ≤ i → i < (hi tx nx).toNat →
      (ty * nx + BitVec.ofNat 32 i).toNat < lx ∧
      (ty * ny + tx - BitVec.ofNat 32 i).toNat < ly) ∧
    (zi tx ty nx ny).toNat < lz ∧ (zi tx ty nx ny + 1).toNat < lz ∧
    (zi tx ty nx ny + 1 + 1).toNat < lz := by
  obtain ⟨hnc, ⟨hx, hx'⟩, ⟨hy, hy'⟩, hz⟩ :=
    contract tx ty nx ny jobs lx ly lz hLx hLy hLz bz hty htx
  obtain ⟨z0, z1, z2⟩ := zi_toNat tx ty nx ny (by omega) hnc (by omega)
  refine ⟨fun i h1 h2 => ?_, by omega, by omega, by omega⟩
  obtain ⟨e1, _, e2, _, _⟩ := loop_cells tx ty nx ny i (by omega) hx' hy' h1 h2
  omega

end Arith.Mul.MulCols
