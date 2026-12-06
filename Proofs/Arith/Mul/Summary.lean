import Proofs.Arith.Mul.Product
import Proofs.PtxProof

/-! Arithmetic of the `MulCols` and `Carry` kernels: endpoint theorems.

The kernels are `src/math/big/_gen/kernels/mulcols.go` and `carry.go`;
their contracts are the comments at the top of `mulcols_test.go`.

## What is modeled

`MulCols.thread` and `Carry.thread` transcribe the two function bodies
statement by statement as Lean functions from the buffers before one
thread to the output buffer after it. A `uint32`/`uint64` variable is a
`BitVec 32`/`BitVec 64`; `+ - * & << >>` are the wrapping `BitVec`
operations; `uint64(a)` and `uint32(a)` are `BitVec.setWidth`; `a < b` is
`a.toNat < b.toNat`; a buffer is a function from the cell index (a `Nat`)
to its `uint32`; `for i := lo; i < hi; i++` is `loop` (`forLoop`: test
`i < hi`, body, wrapping `i + 1`), equal to `iter` over the counters
`lo, …, hi-1` by `loop_eq_iter`.

Lean definition                      Go source
-----------------------------------  -----------------------------------------
`MulCols.thread`                     mulcols.go:19-62, the body after the
                                     declarations (all variables start at 0)
  `nc := nx + ny; nc := nc - 1`      19-20
  `if ty.toNat < jobs.toNat`,        21, 22 (the else branches: `z` unchanged)
  `if tx.toNat < nc.toNat`
  `MulCols.lo tx ny`                 23-26 (`lo` is 0 unless `tx >= ny`)
  `MulCols.hi tx nx`                 27-30
  `xb`, `yb`                         31, 32-33
  `loop lo hi (MulCols.body …)`      34-46, from `a0 = a1 = 0` (lines 17-18)
  `MulCols.body x y xb yb i (a0,a1)` 35-45: `xi`, `yi`, the two loads, `p`,
                                     `q`, `p = p*q`, `a0 += p & 0xffffffff`,
                                     `a1 += p >> 32`
  `MulCols.acc`                      `(a0, a1)` at line 46
  `MulCols.zi`                       47-49
  `MulCols.words (a0, a1)`           50, 52-54, 57-58: `w` at the three stores
  the three `store`s                 51, 55-56, 59-60
`Carry.thread`                       carry.go:15-47
  `nz`, `nc`                         15, 16
  `if ty = 0`, `if tx < jobs`        17, 18
  `ci`, `zi`, `ze`                   19-20, 21, 22
  `Carry.State`                      `ci`, `cr` and `z` between iterations
  `loop zi ze (Carry.body c)`        23-43, from `cr = 0` (line 14)
  `Carry.body c i s`                 24-42, in order; `store s.z i.toNat w`
                                     is line 36
  `Carry.step w0 w1 w2 cr`           25, 28, 31, 33-35, 37-42 without the
                                     loads and the store (`Carry.body_eq`)
  `Carry.final`                      the state at line 43
  final `store`                      44-45
`colSum x y nx ny c`                 the contract's `S_c`
`job b j n`                          the contract's `x_j = x[j*nx : (j+1)*nx]`
`value x n`, `decode`, `cells`       little-endian limbs as a natural number

## What is not modeled

* The link from the Go source text to these functions is a transcription
  by hand. It is not a theorem here.
* Go's bounds checks: the model does not fault. `MulCols.in_bounds` and
  `Carry.in_bounds` state separately that every index is in bounds.
* The buffers of a thread are distinct objects of the model. `x` and `y`
  may be the same (squares); if the output buffer aliased an input the
  model would not describe the kernel.
* A launch. The theorems are about one thread. `product` assumes a column
  buffer that holds each `MulCols` thread's cells; `product_sequential`
  discharges that for one sequential order of one job's threads only.
  `MulCols.cells_disjoint` and `Carry.limbs_disjoint` are the arithmetic
  facts behind disjoint writes.

## Which preconditions are used

`MulCols`, for a working thread (`ty < jobs`, `tx < nx+ny-1`):
* `nx + ny ≤ 2^32`, so that `nc` is exact (the sum `nx + ny` alone may wrap);
* `ty*nx + nx ≤ 2^32`, so that `xb` and `xi = xb + i` are exact;
* `ty*ny + ny ≤ 2^32`, so that `yi = yb - i` is exact. No condition on
  `yb = ty*ny + tx`: if it wraps, `yb - i` is still the right cell;
* `3*(ty*nc + tx) + 2 < 2^32`, for `zi` and the two increments;
* nothing for `lo` and `hi`: `tx < nc` already excludes the one wrapping
  case of `lo + 1` (`ny = 0`, `tx = 2^32-1`, `MulCols.lo_wraps`);
* nothing for the u64 accumulators: the loop runs at most
  `min(nx, ny) < 2^32` times and `acc_inv` holds for up to `2^32` terms.
The four index conditions follow from the documented contract
(`MulCols.contract`), of which only `3*jobs*nc ≤ len(z) ≤ 2^32` is used.
`nx, ny ≥ 1` is not used by the value theorem; `nx + ny ≥ 1` is what makes
`nc` exact for the guard of the other threads (`mulcols_idle`).

`Carry`, for a working thread (`ty = 0`, `tx < jobs`):
* `nx + ny ≥ 1` and `3*(tx*nc + nc) ≤ 2^32`, which imply that `nz`, `nc`,
  `ci`, `zi`, `ze` and the counters are exact (`Carry.limbs_fit`);
* every column at most `m·(2^32-1)^2` for some `m ≤ 2^32`: used only for
  the last addition `cr = s1 + s2`, which can wrap without it
  (`Carry.step_wraps`); the other four u64 operations of an iteration
  never wrap (`Carry.step_exact`);
* the weighted column sum below `2^(32·(nx+ny))`: used only for the final
  `uint32(cr)`.
The last two are proved, not assumed, when the columns are those of a
product (`carry_product`). -/
namespace Arith.Mul.Summary

/-! ### MulCols -/

/-- The loop counters are exactly the index set of column `tx`. -/
theorem mulcols_range (tx nx ny : U32) (i : Nat) (h : tx.toNat + 1 - ny.toNat < 2^32) :
    ((MulCols.lo tx ny).toNat ≤ i ∧ i < (MulCols.hi tx nx).toNat) ↔
      (i < nx.toNat ∧ tx.toNat - i < ny.toNat ∧ i ≤ tx.toNat) :=
  MulCols.loop_range tx nx ny i h

/-- Every index of a working thread is in bounds under the contract. -/
theorem mulcols_bounds (tx ty nx ny jobs : U32) (lx ly lz : Nat)
    (hLx : jobs.toNat * nx.toNat ≤ lx) (hLy : jobs.toNat * ny.toNat ≤ ly)
    (hLz : 3 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) ≤ lz) (bz : lz ≤ 2^32)
    (hty : ty.toNat < jobs.toNat) (htx : tx.toNat < nx.toNat + ny.toNat - 1) :
    (∀ i, (MulCols.lo tx ny).toNat ≤ i → i < (MulCols.hi tx nx).toNat →
      (ty * nx + BitVec.ofNat 32 i).toNat < lx ∧
      (ty * ny + tx - BitVec.ofNat 32 i).toNat < ly) ∧
    (MulCols.zi tx ty nx ny).toNat < lz ∧ (MulCols.zi tx ty nx ny + 1).toNat < lz ∧
    (MulCols.zi tx ty nx ny + 1 + 1).toNat < lz :=
  MulCols.in_bounds tx ty nx ny jobs lx ly lz hLx hLy hLz bz hty htx

/-- The accumulators after `n ≤ 2^32` iterations from zero, for any
    buffers and any `xb`, `yb`, starting counter `lo`: sums of the low and
    of the high halves of the exact products, with no wraparound. -/
theorem mulcols_accumulators (x y : Buf) (xb yb : U32) (lo n : Nat) (hn : n ≤ 2^32) :
    let a := iter (fun k => MulCols.body x y xb yb (BitVec.ofNat 32 k)) lo n (0, 0)
    a.1.toNat = sum n (fun k => MulCols.term x y xb yb (BitVec.ofNat 32 (lo + k)) % 2^32) ∧
    a.2.toNat = sum n (fun k => MulCols.term x y xb yb (BitVec.ofNat 32 (lo + k)) / 2^32) ∧
    a.1.toNat ≤ n * 4294967295 ∧ a.2.toNat ≤ n * 4294967294 ∧
    a.1.toNat + 2^32 * a.2.toNat =
      sum n (fun k => MulCols.term x y xb yb (BitVec.ofNat 32 (lo + k))) := by
  obtain ⟨a, b, c, d⟩ := MulCols.acc_inv x y xb yb lo n hn
  exact ⟨a, b, c, d, MulCols.acc_sum x y xb yb lo n hn⟩

/-- The three words computed after the loop are the column, exactly. -/
theorem mulcols_words (tx ty : U32) (x y : Buf) (nx ny : U32)
    (hlo : tx.toNat + 1 - ny.toNat < 2^32)
    (hx : ty.toNat * nx.toNat + nx.toNat ≤ 2^32)
    (hy : ty.toNat * ny.toNat + ny.toNat ≤ 2^32) :
    (MulCols.words (MulCols.acc tx ty x y nx ny)).1.toNat +
        2^32 * (MulCols.words (MulCols.acc tx ty x y nx ny)).2.1.toNat +
        2^64 * (MulCols.words (MulCols.acc tx ty x y nx ny)).2.2.toNat =
      colSum (job x ty.toNat nx.toNat) (job y ty.toNat ny.toNat) nx.toNat ny.toNat tx.toNat ∧
    colSum (job x ty.toNat nx.toNat) (job y ty.toNat ny.toNat) nx.toNat ny.toNat tx.toNat <
      2^96 :=
  ⟨MulCols.words_acc tx ty x y nx ny hlo hx hy, MulCols.column_lt _ _ nx ny _⟩

/-- One working thread: its three cells of `z` hold the column, and it
    changes nothing else. -/
theorem mulcols_thread (tx ty : U32) (z x y : Buf) (nx ny jobs : U32)
    (hnc : nx.toNat + ny.toNat ≤ 2^32)
    (hty : ty.toNat < jobs.toNat) (htx : tx.toNat < nx.toNat + ny.toNat - 1)
    (hx : ty.toNat * nx.toNat + nx.toNat ≤ 2^32)
    (hy : ty.toNat * ny.toNat + ny.toNat ≤ 2^32)
    (hz : 3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + 2 < 2^32) :
    let z' := MulCols.thread tx ty z x y nx ny jobs
    let b := 3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat)
    (z' b).toNat + 2^32 * (z' (b + 1)).toNat + 2^64 * (z' (b + 2)).toNat =
      colSum (job x ty.toNat nx.toNat) (job y ty.toNat ny.toNat) nx.toNat ny.toNat tx.toNat ∧
    (∀ k, k ≠ b → k ≠ b + 1 → k ≠ b + 2 → z' k = z k) := by
  obtain ⟨a, _, c⟩ := MulCols.thread_spec tx ty z x y nx ny jobs hnc hty htx hx hy hz
  exact ⟨a, c⟩

/-- The same under the documented launch contract. -/
theorem mulcols_thread_contract (tx ty : U32) (z x y : Buf) (nx ny jobs : U32) (lz : Nat)
    (hLz : 3 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) ≤ lz) (bz : lz ≤ 2^32)
    (hty : ty.toNat < jobs.toNat) (htx : tx.toNat < nx.toNat + ny.toNat - 1) :
    let z' := MulCols.thread tx ty z x y nx ny jobs
    let b := 3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat)
    (z' b).toNat + 2^32 * (z' (b + 1)).toNat + 2^64 * (z' (b + 2)).toNat =
      colSum (job x ty.toNat nx.toNat) (job y ty.toNat ny.toNat) nx.toNat ny.toNat tx.toNat ∧
    (∀ k, k ≠ b → k ≠ b + 1 → k ≠ b + 2 → z' k = z k) := by
  obtain ⟨hnc, ⟨_, hx⟩, ⟨_, hy⟩, hz⟩ := MulCols.contract tx ty nx ny jobs _ _ lz
    (Nat.le_refl _) (Nat.le_refl _) hLz bz hty htx
  exact mulcols_thread tx ty z x y nx ny jobs hnc hty htx hx hy (by omega)

/-- A thread outside the work changes nothing. -/
theorem mulcols_idle (tx ty : U32) (z x y : Buf) (nx ny jobs : U32)
    (h1 : 1 ≤ nx.toNat + ny.toNat) (hnc : nx.toNat + ny.toNat ≤ 2^32)
    (h : ¬ (ty.toNat < jobs.toNat ∧ tx.toNat < nx.toNat + ny.toNat - 1)) :
    MulCols.thread tx ty z x y nx ny jobs = z :=
  MulCols.thread_idle tx ty z x y nx ny jobs (by rw [MulCols.nc_toNat nx ny h1 hnc]; exact h)

/-- Columns and product. -/
theorem columns_product (x y : Buf) (nx ny : Nat) :
    sum (nx + ny - 1) (fun c => colSum x y nx ny c * 2^(32*c)) = value x nx * value y ny :=
  colSum_product x y nx ny

/-! ### Carry -/

/-- One iteration on the words of a column: four operations never wrap;
    if `(column + cr) >> 32` fits in a `uint64` the fifth does not either,
    the limb is `(column + cr) mod 2^32` and the new carry is
    `(column + cr) >> 32`. -/
theorem carry_step (w0 w1 w2 : U32) (cr : U64)
    (h : (Carry.col w0 w1 w2 + cr.toNat) / 2^32 < 2^64) :
    ((w0.setWidth 64 : U64) + (cr &&& 4294967295)).toNat = w0.toNat + cr.toNat % 2^32 ∧
    ((w1.setWidth 64 : U64) + (cr >>> (32 : Nat))).toNat = w1.toNat + cr.toNat / 2^32 ∧
    ((w1.setWidth 64 : U64) + (cr >>> (32 : Nat)) +
        (((w0.setWidth 64 : U64) + (cr &&& 4294967295)) >>> (32 : Nat))).toNat =
      w1.toNat + cr.toNat / 2^32 + (w0.toNat + cr.toNat % 2^32) / 2^32 ∧
    ((w2.setWidth 64 : U64) <<< (32 : Nat)).toNat = w2.toNat * 2^32 ∧
    w1.toNat + cr.toNat / 2^32 + (w0.toNat + cr.toNat % 2^32) / 2^32 + w2.toNat * 2^32 =
      (Carry.col w0 w1 w2 + cr.toNat) / 2^32 ∧
    (Carry.step w0 w1 w2 cr).1.toNat = (Carry.col w0 w1 w2 + cr.toNat) % 2^32 ∧
    (Carry.step w0 w1 w2 cr).2.toNat = (Carry.col w0 w1 w2 + cr.toNat) / 2^32 := by
  obtain ⟨a, b, c, d⟩ := Carry.step_exact w0 w1 w2 cr
  obtain ⟨e, f, g⟩ := Carry.step_value w0 w1 w2 cr h
  exact ⟨a, b, c, d, g, e, f⟩

/-- The running carry bound of the contract, and the sharper one used. -/
theorem carry_bound (m s cr : Nat) (hs : s ≤ m * (4294967295 * 4294967295)) :
    (cr ≤ m * 4294967295 → (s + cr) / 2^32 ≤ m * 4294967295) ∧
    (cr < m * 2^32 → (s + cr) / 2^32 < m * 2^32) :=
  ⟨Carry.carry_bound m s cr hs, Carry.carry_bound_lt m s cr hs⟩

/-- The loop invariant after every column `k ≤ n`. -/
theorem carry_invariant (c z : Buf) (cb zb m n : Nat)
    (hcb : cb + 3*n ≤ 2^32) (hzb : zb + n ≤ 2^32) (hm : m ≤ 2^32)
    (hcol : ∀ k, k < n → Carry.column c cb k ≤ m * (4294967295 * 4294967295))
    (k : Nat) (hk : k ≤ n) :
    let s := iter (fun k => Carry.body c (BitVec.ofNat 32 k)) zb k ⟨BitVec.ofNat 32 cb, 0, z⟩
    value (fun i => s.z (zb + i)) k + 2^(32*k) * s.cr.toNat =
      sum k (fun i => Carry.column c cb i * 2^(32*i)) ∧
    s.cr.toNat ≤ m * 4294967295 ∧
    (∀ i, i < zb ∨ zb + k ≤ i → s.z i = z i) := by
  have inv := Carry.loop_prefix c z cb zb m n hcb hzb hm hcol k hk
  exact ⟨inv.value, inv.bound, inv.frame⟩

/-- Every index of a working thread is in bounds under the contract. -/
theorem carry_bounds (tx nx ny jobs : U32) (z c : Buf) (lc lz : Nat)
    (h1 : 1 ≤ nx.toNat + ny.toNat)
    (hLc : 3 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) ≤ lc) (bc : lc ≤ 2^32)
    (hLz : jobs.toNat * (nx.toNat + ny.toNat) ≤ lz) (htx : tx.toNat < jobs.toNat) :
    (tx * (nx + ny)).toNat = tx.toNat * (nx.toNat + ny.toNat) ∧
    (tx * (nx + ny) + (nx + ny - 1)).toNat =
      tx.toNat * (nx.toNat + ny.toNat) + (nx.toNat + ny.toNat - 1) ∧
    tx.toNat * (nx.toNat + ny.toNat) + (nx.toNat + ny.toNat - 1) < lz ∧
    (∀ k, k < nx.toNat + ny.toNat - 1 →
      (BitVec.ofNat 32 (tx.toNat * (nx.toNat + ny.toNat) + k)).toNat =
        tx.toNat * (nx.toNat + ny.toNat) + k ∧
      tx.toNat * (nx.toNat + ny.toNat) + k < lz ∧
      ∀ s, s = iter (fun k => Carry.body c (BitVec.ofNat 32 k))
          (tx.toNat * (nx.toNat + ny.toNat)) k ⟨tx * (nx + ny - 1) * 3, 0, z⟩ →
        s.ci.toNat = 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) ∧
        (s.ci + 1).toNat = 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) + 1 ∧
        (s.ci + 1 + 1).toNat = 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) + 2 ∧
        3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) + 2 < lc) :=
  Carry.in_bounds tx nx ny jobs z c lc lz h1 hLc bc hLz htx

/-- A thread outside the work changes nothing. -/
theorem carry_idle (tx ty : U32) (z c : Buf) (nx ny jobs : U32)
    (h : ¬ (ty = 0 ∧ tx.toNat < jobs.toNat)) : Carry.thread tx ty z c nx ny jobs = z :=
  Carry.thread_idle tx ty z c nx ny jobs h

/-- One working thread on the columns of a product: the `nx+ny` limbs it
    writes decode to the product, the final carry fits in 32 bits, and it
    changes nothing else. -/
theorem carry_product (tx ty : U32) (z c x y : Buf) (nx ny jobs : U32)
    (hty : ty = 0) (htx : tx.toNat < jobs.toNat)
    (h1 : 1 ≤ nx.toNat + ny.toNat)
    (hc : 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + (nx.toNat + ny.toNat - 1)) ≤ 2^32)
    (hcols : ∀ k, k < nx.toNat + ny.toNat - 1 →
      Carry.column c (3 * (tx.toNat * (nx.toNat + ny.toNat - 1))) k =
        colSum (job x tx.toNat nx.toNat) (job y tx.toNat ny.toNat) nx.toNat ny.toNat k) :
    (Carry.final tx z c nx ny).cr.toNat < 2^32 ∧
    decode (cells (Carry.thread tx ty z c nx ny jobs) (tx.toNat * (nx.toNat + ny.toNat))
        (nx.toNat + ny.toNat)) =
      value (job x tx.toNat nx.toNat) nx.toNat * value (job y tx.toNat ny.toNat) ny.toNat ∧
    (∀ i, i < tx.toNat * (nx.toNat + ny.toNat) ∨
        tx.toNat * (nx.toNat + ny.toNat) + (nx.toNat + ny.toNat) ≤ i →
      Carry.thread tx ty z c nx ny jobs i = z i) :=
  Carry.thread_product tx ty z c x y nx ny jobs hty htx h1 hc hcols

/-! ### MulCols, then Carry -/

/-- **Product.** Under the documented contract (`nx, ny ≥ 1`, at most
    `2^32` column cells) and for a job `j < jobs`: if the column buffer `c`
    holds, for every column `k` of job `j`, the three cells that `MulCols`
    thread `(k, j)` stores, then `Carry` thread `(j, 0)` leaves in
    `z[j*(nx+ny) : (j+1)*(nx+ny)]` the limbs of `x_j·y_j`, with a final
    carry below `2^32`, and changes no other cell of `z`. -/
theorem product (j ty : U32) (z c x y : Buf) (nx ny jobs : U32)
    (hx1 : 1 ≤ nx.toNat) (hy1 : 1 ≤ ny.toNat)
    (hlen : 3 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) ≤ 2^32)
    (hty : ty = 0) (hj : j.toNat < jobs.toNat)
    (hcols : ∀ k, k < nx.toNat + ny.toNat - 1 → ∃ z0, ∀ r, r < 3 →
      c (3 * (j.toNat * (nx.toNat + ny.toNat - 1) + k) + r) =
        MulCols.thread (BitVec.ofNat 32 k) j z0 x y nx ny jobs
          (3 * (j.toNat * (nx.toNat + ny.toNat - 1) + k) + r)) :
    (Carry.final j z c nx ny).cr.toNat < 2^32 ∧
    decode (cells (Carry.thread j ty z c nx ny jobs) (j.toNat * (nx.toNat + ny.toNat))
        (nx.toNat + ny.toNat)) =
      value (job x j.toNat nx.toNat) nx.toNat * value (job y j.toNat ny.toNat) ny.toNat ∧
    (∀ i, i < j.toNat * (nx.toNat + ny.toNat) ∨
        j.toNat * (nx.toNat + ny.toNat) + (nx.toNat + ny.toNat) ≤ i →
      Carry.thread j ty z c nx ny jobs i = z i) := by
  obtain ⟨_, ⟨_, hx⟩, ⟨_, hy⟩, _⟩ := MulCols.contract 0 j nx ny jobs _ _ _
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hlen hj
    (show (0 : U32).toNat < nx.toNat + ny.toNat - 1 by show 0 < _; omega)
  obtain ⟨_, hc, _⟩ := Carry.contract j nx ny jobs _ _ (Nat.le_refl _) hlen (Nat.le_refl _) hj
  exact mul_correct j ty z c x y nx ny jobs hty hj (by omega) hx hy hc hcols

/-- `product` read off the cells: the `nx+ny` output cells of job `j` decode
    to the product of the decodings of its `nx` and `ny` input cells. -/
theorem product_cells (j ty : U32) (z c x y : Buf) (nx ny jobs : U32)
    (hx1 : 1 ≤ nx.toNat) (hy1 : 1 ≤ ny.toNat)
    (hlen : 3 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) ≤ 2^32)
    (hty : ty = 0) (hj : j.toNat < jobs.toNat)
    (hcols : ∀ k, k < nx.toNat + ny.toNat - 1 → ∃ z0, ∀ r, r < 3 →
      c (3 * (j.toNat * (nx.toNat + ny.toNat - 1) + k) + r) =
        MulCols.thread (BitVec.ofNat 32 k) j z0 x y nx ny jobs
          (3 * (j.toNat * (nx.toNat + ny.toNat - 1) + k) + r)) :
    decode (cells (Carry.thread j ty z c nx ny jobs) (j.toNat * (nx.toNat + ny.toNat))
        (nx.toNat + ny.toNat)) =
      decode (cells x (j.toNat * nx.toNat) nx.toNat) *
        decode (cells y (j.toNat * ny.toNat) ny.toNat) := by
  rw [← value_job x, ← value_job y]
  exact (product j ty z c x y nx ny jobs hx1 hy1 hlen hty hj hcols).2.1

/-- **Product, closed form** for one sequential order of the job's
    `MulCols` threads (`MulCols.runJob`: columns `0, …, nc-1` in order, on
    any column buffer `zc`), followed by `Carry` thread `(j, 0)`. -/
theorem product_sequential (j ty : U32) (z zc x y : Buf) (nx ny jobs : U32)
    (hx1 : 1 ≤ nx.toNat) (hy1 : 1 ≤ ny.toNat)
    (hlen : 3 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) ≤ 2^32)
    (hty : ty = 0) (hj : j.toNat < jobs.toNat) :
    decode (cells
        (Carry.thread j ty z
          (MulCols.runJob j zc x y nx ny jobs (nx.toNat + ny.toNat - 1)) nx ny jobs)
        (j.toNat * (nx.toNat + ny.toNat)) (nx.toNat + ny.toNat)) =
      value (job x j.toNat nx.toNat) nx.toNat * value (job y j.toNat ny.toNat) ny.toNat := by
  obtain ⟨_, ⟨_, hx⟩, ⟨_, hy⟩, _⟩ := MulCols.contract 0 j nx ny jobs _ _ _
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hlen hj
    (show (0 : U32).toNat < nx.toNat + ny.toNat - 1 by show 0 < _; omega)
  obtain ⟨_, hc, _⟩ := Carry.contract j nx ny jobs _ _ (Nat.le_refl _) hlen (Nat.le_refl _) hj
  exact pipeline j ty z zc x y nx ny jobs hty hj (by omega) hx hy hc

/-! ### The conventions of the Add proof

`value` and `decode` are `PtxProof.inputValue` and `PtxProof.decode`. -/

theorem value_eq_inputValue (x : Buf) (n : Nat) : value x n = PtxProof.inputValue x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show value x n + 2^(32*n) * (x n).toNat =
      PtxProof.inputValue x n + (2^32)^n * (x n).toNat
    rw [ih, Nat.pow_mul]

theorem decode_eq_decode (ws : List U32) : decode ws = PtxProof.decode ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    show w.toNat + 2^32 * decode ws = w.toNat + 2^32 * PtxProof.decode ws
    rw [ih]

end Arith.Mul.Summary
