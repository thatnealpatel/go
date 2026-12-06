import Proofs.Arith.Mul.MulCols

/-! Arithmetic model of one thread of `Carry`
(`src/math/big/_gen/kernels/carry.go`) and its value theorems.

`thread` is the kernel body, statement by statement, as a function on the
output buffer `z`, in the conventions of `MulCols.lean`. The loop state is
the pair of variables `ci`, `cr` that survive an iteration, and `z`. -/
namespace Arith.Mul.Carry

/-- What an iteration of the loop passes to the next: `ci`, `cr`, and `z`. -/
structure State where
  ci : U32
  cr : U64
  z : Buf

/-- One iteration of the loop at counter `i`. -/
def body (c : Buf) (i : U32) (s : State) : State :=
  let w := c s.ci.toNat
  let s0 : U64 := w.setWidth 64
  let ci := s.ci + 1
  let w := c ci.toNat
  let s1 : U64 := w.setWidth 64
  let ci := ci + 1
  let w := c ci.toNat
  let s2 : U64 := w.setWidth 64
  let ci := ci + 1
  let t := s.cr &&& 4294967295
  let s0 := s0 + t
  let w : U32 := s0.setWidth 32
  let z := store s.z i.toNat w
  let t := s.cr >>> (32 : Nat)
  let s1 := s1 + t
  let t := s0 >>> (32 : Nat)
  let s1 := s1 + t
  let s2 := s2 <<< (32 : Nat)
  let cr := s1 + s2
  ⟨ci, cr, z⟩

/-- The state after the loop. -/
def final (tx : U32) (z c : Buf) (nx ny : U32) : State :=
  loop (tx * (nx + ny)) (tx * (nx + ny) + (nx + ny - 1)) (body c)
    ⟨tx * (nx + ny - 1) * 3, 0, z⟩

/-- The body of `Carry` for thread `(tx, ty)`: the output buffer `z` after
    the thread, given the column buffer `c`. -/
def thread (tx ty : U32) (z c : Buf) (nx ny jobs : U32) : Buf :=
  let nz := nx + ny
  let nc := nz - 1
  if ty = 0 then
    if tx.toNat < jobs.toNat then
      let ci := tx * nc
      let ci := ci * 3
      let zi := tx * nz
      let ze := zi + nc
      let s := loop zi ze (body c) ⟨ci, (0 : U64), z⟩
      let cr := s.cr
      let z := s.z
      let w : U32 := cr.setWidth 32
      store z ze.toNat w
    else z
  else z

/-- A thread outside the work (`ty ≠ 0` or `tx ≥ jobs`) stores nothing. -/
theorem thread_idle (tx ty : U32) (z c : Buf) (nx ny jobs : U32)
    (h : ¬ (ty = 0 ∧ tx.toNat < jobs.toNat)) : thread tx ty z c nx ny jobs = z := by
  unfold thread
  by_cases h1 : ty = 0
  · have h2 : ¬ tx.toNat < jobs.toNat := fun h2 => h ⟨h1, h2⟩
    simp only [h1, h2, ite_true, ite_false]
  · simp only [h1, ite_false]

/-- A working thread runs the loop and stores `uint32(cr)` at `ze`. -/
theorem thread_active (tx ty : U32) (z c : Buf) (nx ny jobs : U32)
    (h1 : ty = 0) (h2 : tx.toNat < jobs.toNat) :
    thread tx ty z c nx ny jobs =
      store (final tx z c nx ny).z (tx * (nx + ny) + (nx + ny - 1)).toNat
        ((final tx z c nx ny).cr.setWidth 32) := by
  unfold thread
  simp only [h1, h2, ite_true]
  rfl

/-! ### One column -/

/-- The 96-bit value of three little-endian words. -/
def col (w0 w1 w2 : U32) : Nat := w0.toNat + 2^32 * w1.toNat + 2^64 * w2.toNat

/-- The arithmetic of one iteration: from the column words and `cr` to
    the stored limb and the next `cr`. -/
def step (w0 w1 w2 : U32) (cr : U64) : U32 × U64 :=
  let s0 : U64 := w0.setWidth 64
  let s1 : U64 := w1.setWidth 64
  let s2 : U64 := w2.setWidth 64
  let t := cr &&& 4294967295
  let s0 := s0 + t
  let w : U32 := s0.setWidth 32
  let t := cr >>> (32 : Nat)
  let s1 := s1 + t
  let t := s0 >>> (32 : Nat)
  let s1 := s1 + t
  let s2 := s2 <<< (32 : Nat)
  let cr := s1 + s2
  (w, cr)

/-- `body` is `step` on the three words loaded at `ci`, `ci+1`, `ci+2`,
    with the limb stored at `z[i]` and `ci` advanced by three. -/
theorem body_eq (c : Buf) (i : U32) (s : State) :
    body c i s =
      ⟨s.ci + 1 + 1 + 1,
        (step (c s.ci.toNat) (c (s.ci + 1).toNat) (c (s.ci + 1 + 1).toNat) s.cr).2,
        store s.z i.toNat
          (step (c s.ci.toNat) (c (s.ci + 1).toNat) (c (s.ci + 1 + 1).toNat) s.cr).1⟩ := rfl

/-- Four of the five u64 operations of an iteration are exact for every
    input: `s0 + t`, `s1 + t`, `s1 + t` again, and `s2 << 32`. -/
theorem step_exact (w0 w1 w2 : U32) (cr : U64) :
    ((w0.setWidth 64 : U64) + (cr &&& 4294967295)).toNat = w0.toNat + cr.toNat % 2^32 ∧
    ((w1.setWidth 64 : U64) + (cr >>> (32 : Nat))).toNat = w1.toNat + cr.toNat / 2^32 ∧
    ((w1.setWidth 64 : U64) + (cr >>> (32 : Nat)) +
        (((w0.setWidth 64 : U64) + (cr &&& 4294967295)) >>> (32 : Nat))).toNat =
      w1.toNat + cr.toNat / 2^32 + (w0.toNat + cr.toNat % 2^32) / 2^32 ∧
    ((w2.setWidth 64 : U64) <<< (32 : Nat)).toNat = w2.toNat * 2^32 := by
  have h0 := w0.isLt
  have h1 := w1.isLt
  have h2 := w2.isLt
  have hc := cr.isLt
  have a : ((w0.setWidth 64 : U64) + (cr &&& 4294967295)).toNat =
      w0.toNat + cr.toNat % 2^32 := by
    rw [BitVec.toNat_add, widen_toNat, lo32_toNat]; omega
  have b : ((w1.setWidth 64 : U64) + (cr >>> (32 : Nat))).toNat =
      w1.toNat + cr.toNat / 2^32 := by
    rw [BitVec.toNat_add, widen_toNat, hi32_toNat]; omega
  refine ⟨a, b, ?_, ?_⟩
  · rw [BitVec.toNat_add, b, hi32_toNat, a]; omega
  · rw [shl32_toNat, widen_toNat]; omega

/-- With `v = column + cr`: if `v >> 32` fits in 64 bits, the last addition
    `cr = s1 + s2` does not wrap either, the stored limb is `v mod 2^32`
    and the new `cr` is `v >> 32`. -/
theorem step_value (w0 w1 w2 : U32) (cr : U64)
    (h : (col w0 w1 w2 + cr.toNat) / 2^32 < 2^64) :
    (step w0 w1 w2 cr).1.toNat = (col w0 w1 w2 + cr.toNat) % 2^32 ∧
    (step w0 w1 w2 cr).2.toNat = (col w0 w1 w2 + cr.toNat) / 2^32 ∧
    w1.toNat + cr.toNat / 2^32 + (w0.toNat + cr.toNat % 2^32) / 2^32 + w2.toNat * 2^32 =
      (col w0 w1 w2 + cr.toNat) / 2^32 := by
  obtain ⟨a, _, c, d⟩ := step_exact w0 w1 w2 cr
  unfold col at h ⊢
  refine ⟨?_, ?_, by omega⟩
  · show (((w0.setWidth 64 : U64) + (cr &&& 4294967295)).setWidth 32 : U32).toNat = _
    rw [narrow_toNat, a]; omega
  · show ((w1.setWidth 64 : U64) + (cr >>> (32 : Nat)) +
      (((w0.setWidth 64 : U64) + (cr &&& 4294967295)) >>> (32 : Nat)) +
      ((w2.setWidth 64 : U64) <<< (32 : Nat))).toNat = _
    rw [BitVec.toNat_add, c, d]; omega

/-- The hypothesis of `step_value` is needed: on words that are not within
    the contract's column bound the last addition can wrap. Two columns
    `(0, 2^32-1, 2^32-1)` from `cr = 0`: the first leaves `cr = 2^64-1`,
    and in the second `s1 + s2` wraps to `2^32-2` where
    `(column + cr) >> 32` is `2^64 + 2^32 - 2`. -/
theorem step_wraps :
    (step 0 0xffffffff 0xffffffff 0).2 = 0xffffffffffffffff ∧
    (step 0 0xffffffff 0xffffffff 0xffffffffffffffff).2.toNat = 2^32 - 2 ∧
    (col 0 0xffffffff 0xffffffff + (0xffffffffffffffff : U64).toNat) / 2^32 =
      2^64 + 2^32 - 2 := by decide

/-- The running carry bound. If a column is at most `m·(2^32-1)^2` and
    `cr ≤ m·(2^32-1)`, then `(column + cr) >> 32 ≤ m·(2^32-1)` again. -/
theorem carry_bound (m s cr : Nat) (hs : s ≤ m * (4294967295 * 4294967295))
    (hcr : cr ≤ m * 4294967295) : (s + cr) / 2^32 ≤ m * 4294967295 := by
  omega

/-- The same step as the contract in `mulcols_test.go` words it: if a
    column is at most `m·(2^32-1)^2` and `cr < m·2^32`, then
    `(column + cr) >> 32 < m·2^32`. -/
theorem carry_bound_lt (m s cr : Nat) (hs : s ≤ m * (4294967295 * 4294967295))
    (hcr : cr < m * 2^32) : (s + cr) / 2^32 < m * 2^32 := by
  omega

/-! ### The loop -/

/-- Column `k` of the job whose columns start at cell `cb` of `c`. -/
def column (c : Buf) (cb k : Nat) : Nat :=
  col (c (cb + 3*k)) (c (cb + 3*k + 1)) (c (cb + 3*k + 2))

/-- The loop invariant after `k` columns, for a job whose columns start at
    cell `cb` of `c` and whose limbs start at cell `zb` of `z`. -/
structure Inv (c z : Buf) (cb zb m k : Nat) (s : State) : Prop where
  /-- `ci` points at column `k` (as a `uint32`). -/
  ci : s.ci = BitVec.ofNat 32 (cb + 3*k)
  /-- The running carry bound, `cr ≤ m·(2^32-1)`. -/
  bound : s.cr.toNat ≤ m * 4294967295
  /-- Limbs written so far plus `cr·2^(32k)` are the columns so far. -/
  value : value (fun i => s.z (zb + i)) k + 2^(32*k) * s.cr.toNat =
    sum k (fun i => column c cb i * 2^(32*i))
  /-- Only the `k` limbs have been written. -/
  frame : ∀ i, i < zb ∨ zb + k ≤ i → s.z i = z i

/-- One iteration on a state whose `ci` points at column `k`: it reads the
    three words of column `k` and, given the bounds, forms
    `v = column + cr` without wrapping. -/
theorem body_spec (c : Buf) (i : U32) (s : State) (cb k m : Nat)
    (hci : s.ci = BitVec.ofNat 32 (cb + 3*k)) (hb : cb + 3*k + 2 < 2^32) (hm : m ≤ 2^32)
    (hcol : column c cb k ≤ m * (4294967295 * 4294967295))
    (hcr : s.cr.toNat ≤ m * 4294967295) :
    (body c i s).ci = BitVec.ofNat 32 (cb + 3*(k+1)) ∧
    (body c i s).cr.toNat = (column c cb k + s.cr.toNat) / 2^32 ∧
    (body c i s).cr.toNat ≤ m * 4294967295 ∧
    ∃ w : U32, w.toNat = (column c cb k + s.cr.toNat) % 2^32 ∧
      (body c i s).z = store s.z i.toNat w := by
  have o1 : (1 : U32).toNat = 1 := rfl
  have e0 : s.ci.toNat = cb + 3*k := by
    rw [hci, BitVec.toNat_ofNat]; omega
  have e1 : (s.ci + 1).toNat = cb + 3*k + 1 := by
    rw [BitVec.toNat_add, e0, o1]; omega
  have e2 : (s.ci + 1 + 1).toNat = cb + 3*k + 2 := by
    rw [BitVec.toNat_add, e1, o1]; omega
  have ec : col (c s.ci.toNat) (c (s.ci + 1).toNat) (c (s.ci + 1 + 1).toNat) =
      column c cb k := by
    rw [e0, e1, e2]; rfl
  have hq := carry_bound m (column c cb k) s.cr.toNat hcol hcr
  have hv := step_value (c s.ci.toNat) (c (s.ci + 1).toNat) (c (s.ci + 1 + 1).toNat) s.cr
    (by rw [ec]; omega)
  rw [ec] at hv
  refine ⟨?_, hv.2.1, ?_, _, hv.1, rfl⟩
  · show s.ci + 1 + 1 + 1 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, e2, o1, BitVec.toNat_ofNat]
    omega
  · have : (body c i s).cr.toNat = (column c cb k + s.cr.toNat) / 2^32 := hv.2.1
    omega

/-- **Carry, loop invariant.** After the loop over `n` columns with every
    column at most `m·(2^32-1)^2`, `m ≤ 2^32`: the `n` limbs written plus
    `cr·2^(32n)` are the weighted sum of the columns, `cr ≤ m·(2^32-1)`,
    and no other cell of `z` has changed. The index hypotheses say that
    the cells of the job's columns and limbs have indices below `2^32`. -/
theorem loop_inv (c z : Buf) (cb zb m n : Nat)
    (hcb : cb + 3*n ≤ 2^32) (hzb : zb + n ≤ 2^32) (hm : m ≤ 2^32)
    (hcol : ∀ k, k < n → column c cb k ≤ m * (4294967295 * 4294967295)) :
    Inv c z cb zb m n
      (iter (fun k => body c (BitVec.ofNat 32 k)) zb n ⟨BitVec.ofNat 32 cb, 0, z⟩) := by
  refine iter_induct (Inv c z cb zb m) ⟨rfl, Nat.zero_le _, rfl, fun _ _ => rfl⟩ ?_
  intro k s hk inv
  obtain ⟨hci, hcr, hbnd, w, hw, hz⟩ :=
    body_spec c (BitVec.ofNat 32 (zb + k)) s cb k m inv.ci (by omega) hm (hcol k hk) inv.bound
  have ei : (BitVec.ofNat 32 (zb + k)).toNat = zb + k := by
    rw [BitVec.toNat_ofNat]; omega
  rw [ei] at hz
  generalize body c (BitVec.ofNat 32 (zb + k)) s = s' at hci hcr hbnd hz ⊢
  refine ⟨hci, hbnd, ?_, ?_⟩
  · have hval : value (fun i => s'.z (zb + i)) (k+1) =
        value (fun i => s.z (zb + i)) k + 2^(32*k) * w.toNat := by
      have e : value (fun i => store s.z (zb + k) w (zb + i)) k =
          value (fun i => s.z (zb + i)) k :=
        value_congr (fun i hi => store_other _ _ _ (by omega))
      rw [value_succ, hz, store_same, e]
    have hp : 2^(32*(k+1)) = 2^(32*k) * 2^32 := by rw [Nat.mul_succ, Nat.pow_add]
    have hsplit := Nat.mod_add_div (column c cb k + s.cr.toNat) (2^32)
    have hinv := inv.value
    rw [hval, hw, hcr, hp, sum_succ, ← hinv, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add,
      hsplit, Nat.mul_add, Nat.mul_comm (column c cb k)]
    omega
  · intro i hi
    rw [hz, store_other _ _ _ (by omega)]
    exact inv.frame i (by omega)

/-- The carry bound as the contract states it: `cr < m·2^32` when `m ≥ 1`. -/
theorem Inv.cr_lt {c z : Buf} {cb zb m k : Nat} {s : State} (h : Inv c z cb zb m k s)
    (hm : 1 ≤ m) : s.cr.toNat < m * 2^32 := by
  have := h.bound
  omega

/-- The invariant holds after every column, not only after the last: the
    state after `k ≤ n` iterations is the loop over the first `k` columns. -/
theorem loop_prefix (c z : Buf) (cb zb m n : Nat)
    (hcb : cb + 3*n ≤ 2^32) (hzb : zb + n ≤ 2^32) (hm : m ≤ 2^32)
    (hcol : ∀ k, k < n → column c cb k ≤ m * (4294967295 * 4294967295))
    (k : Nat) (hk : k ≤ n) :
    Inv c z cb zb m k
      (iter (fun k => body c (BitVec.ofNat 32 k)) zb k ⟨BitVec.ofNat 32 cb, 0, z⟩) :=
  loop_inv c z cb zb m k (by omega) (by omega) hm (fun i hi => hcol i (by omega))

/-! ### Indices -/

theorem mul_pred (j n : Nat) (h : 1 ≤ n) : j * n = j * (n - 1) + j := by
  cases n with
  | zero => omega
  | succ n => rw [Nat.add_sub_cancel, Nat.mul_succ]

/-- If the job's `3·nc` column cells have indices up to `2^32`, then so do
    its `nz = nc+1` limb cells, and `nz` itself is below `2^32`. -/
theorem limbs_fit (j n : Nat) (hj : j < 2^32) (h1 : 1 ≤ n)
    (hc : 3 * (j * (n - 1) + (n - 1)) ≤ 2^32) :
    j * n + n ≤ 2^32 ∧ n < 2^32 := by
  have e := mul_pred j n h1
  rcases Nat.eq_zero_or_pos (n - 1) with h0 | hpos
  · have : n = 1 := by omega
    subst this
    omega
  · have := Nat.le_mul_of_pos_right j hpos
    omega

/-- The u32 index computations of a working thread, exact under the
    hypothesis that the job's column cells have indices up to `2^32`. -/
theorem indices (tx nx ny : U32) (h1 : 1 ≤ nx.toNat + ny.toNat)
    (hc : 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + (nx.toNat + ny.toNat - 1)) ≤ 2^32) :
    tx * (nx + ny - 1) * 3 = BitVec.ofNat 32 (3 * (tx.toNat * (nx.toNat + ny.toNat - 1))) ∧
    (tx * (nx + ny)).toNat = tx.toNat * (nx.toNat + ny.toNat) ∧
    (tx * (nx + ny) + (nx + ny - 1)).toNat =
      tx.toNat * (nx.toNat + ny.toNat) + (nx.toNat + ny.toNat - 1) := by
  obtain ⟨f1, f2⟩ := limbs_fit tx.toNat (nx.toNat + ny.toNat) tx.isLt h1 hc
  have hn := MulCols.nc_toNat nx ny h1 (by omega)
  have hz : (nx + ny).toNat = nx.toNat + ny.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt f2
  have e3 : (3 : U32).toNat = 3 := rfl
  have ezi : (tx * (nx + ny)).toNat = tx.toNat * (nx.toNat + ny.toNat) := by
    rw [BitVec.toNat_mul, hz]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ezi, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hn, e3, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_add, ezi, hn]; exact Nat.mod_eq_of_lt (by omega)

/-- `ci` advances by three per iteration, whatever the buffers hold. -/
theorem ci_iter (c : Buf) (zb k : Nat) (s : State) :
    (iter (fun k => body c (BitVec.ofNat 32 k)) zb k s).ci = s.ci + BitVec.ofNat 32 (3*k) := by
  have o1 : (1 : U32).toNat = 1 := rfl
  induction k with
  | zero =>
    apply BitVec.eq_of_toNat_eq
    show s.ci.toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := s.ci.isLt
    omega
  | succ k ih =>
    rw [iter_succ]
    show (iter (fun k => body c (BitVec.ofNat 32 k)) zb k s).ci + 1 + 1 + 1 = _
    rw [ih]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, o1]
    omega

/-- The limb cells of different jobs are different cells. -/
theorem limbs_disjoint {nz j i j' i' : Nat} (h : i < nz) (h' : i' < nz)
    (e : j * nz + i = j' * nz + i') : j = j' ∧ i = i' :=
  index_inj h h' e

/-- The documented contract (`c` of `lc ≥ 3*jobs*nc` cells, `lc ≤ 2^32`, and
    `z` of `lz ≥ jobs*nz` cells) gives the index hypothesis of the thread
    theorems for every working thread, and places the job's cells inside
    the buffers. No bound on `lz` is needed. -/
theorem contract (tx nx ny jobs : U32) (lc lz : Nat)
    (hLc : 3 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) ≤ lc) (bc : lc ≤ 2^32)
    (hLz : jobs.toNat * (nx.toNat + ny.toNat) ≤ lz) (htx : tx.toNat < jobs.toNat) :
    3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + (nx.toNat + ny.toNat - 1)) ≤ lc ∧
    3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + (nx.toNat + ny.toNat - 1)) ≤ 2^32 ∧
    tx.toNat * (nx.toNat + ny.toNat) + (nx.toNat + ny.toNat) ≤ lz := by
  have e : ∀ n : Nat, tx.toNat * n + n ≤ jobs.toNat * n := fun n => by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt htx)
    rwa [Nat.succ_mul] at this
  have a := e (nx.toNat + ny.toNat - 1)
  have b := e (nx.toNat + ny.toNat)
  refine ⟨by omega, by omega, by omega⟩

/-- **Carry, bounds.** Under the documented contract every index a working
    thread uses is in bounds, whatever the buffers hold: the loop counter
    runs over the cells `tx*nz + k`, `k < nc`, of `z`; iteration `k` loads
    the cells `3*(tx*nc + k) + {0,1,2}` of `c`; the final store goes to
    cell `tx*nz + nc` of `z`. -/
theorem in_bounds (tx nx ny jobs : U32) (z c : Buf) (lc lz : Nat)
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
      ∀ s, s = iter (fun k => body c (BitVec.ofNat 32 k)) (tx.toNat * (nx.toNat + ny.toNat)) k
          ⟨tx * (nx + ny - 1) * 3, 0, z⟩ →
        s.ci.toNat = 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) ∧
        (s.ci + 1).toNat = 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) + 1 ∧
        (s.ci + 1 + 1).toNat = 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) + 2 ∧
        3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) + 2 < lc) := by
  obtain ⟨hc, hc', hz⟩ := contract tx nx ny jobs lc lz hLc bc hLz htx
  obtain ⟨eci, ezi, eze⟩ := indices tx nx ny h1 hc'
  obtain ⟨f1, _⟩ := limbs_fit tx.toNat (nx.toNat + ny.toNat) tx.isLt h1 hc'
  have o1 : (1 : U32).toNat = 1 := rfl
  refine ⟨ezi, eze, by omega, fun k hk => ⟨?_, by omega, ?_⟩⟩
  · rw [BitVec.toNat_ofNat]; omega
  · intro s hs
    have e0 : s.ci.toNat = 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) := by
      rw [hs, ci_iter, eci, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have e1 : (s.ci + 1).toNat = 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) + 1 := by
      rw [BitVec.toNat_add, e0, o1]; omega
    have e2 : (s.ci + 1 + 1).toNat = 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) + 2 := by
      rw [BitVec.toNat_add, e1, o1]; omega
    exact ⟨e0, e1, e2, by omega⟩

/-! ### The thread -/

/-- **Carry, one thread, any bounded columns.** For a working thread
    (`ty = 0`, `tx < jobs`) on columns that are each at most
    `m·(2^32-1)^2` with `m ≤ 2^32`: after the loop the `nc` limbs written
    plus `cr·2^(32·nc)` are the weighted sum of the columns and
    `cr ≤ m·(2^32-1)` (so `cr < m·2^32` when `m ≥ 1`), with no u64
    operation having wrapped. -/
theorem final_value (tx : U32) (z c : Buf) (nx ny : U32) (m : Nat)
    (h1 : 1 ≤ nx.toNat + ny.toNat)
    (hc : 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + (nx.toNat + ny.toNat - 1)) ≤ 2^32)
    (hm : m ≤ 2^32)
    (hcol : ∀ k, k < nx.toNat + ny.toNat - 1 →
      column c (3 * (tx.toNat * (nx.toNat + ny.toNat - 1))) k ≤
        m * (4294967295 * 4294967295)) :
    Inv c z (3 * (tx.toNat * (nx.toNat + ny.toNat - 1))) (tx.toNat * (nx.toNat + ny.toNat)) m
      (nx.toNat + ny.toNat - 1) (final tx z c nx ny) := by
  obtain ⟨eci, ezi, eze⟩ := indices tx nx ny h1 hc
  obtain ⟨f1, _⟩ := limbs_fit tx.toNat (nx.toNat + ny.toNat) tx.isLt h1 hc
  have hinv := loop_inv c z (3 * (tx.toNat * (nx.toNat + ny.toNat - 1)))
    (tx.toNat * (nx.toNat + ny.toNat)) m (nx.toNat + ny.toNat - 1) (by omega) (by omega) hm hcol
  unfold final
  rw [loop_eq_iter, eze, ezi, Nat.add_sub_cancel_left, eci]
  exact hinv

/-- **Carry, one thread, columns of a number below `2^(32·(nc+1))`.** If in
    addition the weighted sum of the columns fits in `nc+1` limbs, the
    final `cr` is below `2^32`, so the last store `uint32(cr)` loses
    nothing, and the `nc+1` limbs `z[tx*nz : (tx+1)*nz]` are exactly that
    sum; no other cell of `z` changes. -/
theorem thread_value (tx ty : U32) (z c : Buf) (nx ny jobs : U32) (m : Nat)
    (hty : ty = 0) (htx : tx.toNat < jobs.toNat)
    (h1 : 1 ≤ nx.toNat + ny.toNat)
    (hc : 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + (nx.toNat + ny.toNat - 1)) ≤ 2^32)
    (hm : m ≤ 2^32)
    (hcol : ∀ k, k < nx.toNat + ny.toNat - 1 →
      column c (3 * (tx.toNat * (nx.toNat + ny.toNat - 1))) k ≤
        m * (4294967295 * 4294967295))
    (htop : sum (nx.toNat + ny.toNat - 1)
        (fun k => column c (3 * (tx.toNat * (nx.toNat + ny.toNat - 1))) k * 2^(32*k)) <
      2^(32*(nx.toNat + ny.toNat))) :
    let z' := thread tx ty z c nx ny jobs
    let zb := tx.toNat * (nx.toNat + ny.toNat)
    (final tx z c nx ny).cr.toNat < 2^32 ∧
    value (fun i => z' (zb + i)) (nx.toNat + ny.toNat) =
      sum (nx.toNat + ny.toNat - 1)
        (fun k => column c (3 * (tx.toNat * (nx.toNat + ny.toNat - 1))) k * 2^(32*k)) ∧
    (∀ i, i < zb ∨ zb + (nx.toNat + ny.toNat) ≤ i → z' i = z i) := by
  have inv := final_value tx z c nx ny m h1 hc hm hcol
  obtain ⟨_, _, eze⟩ := indices tx nx ny h1 hc
  dsimp only
  rw [thread_active tx ty z c nx ny jobs hty htx, eze]
  generalize final tx z c nx ny = s at inv ⊢
  obtain ⟨n, hn⟩ : ∃ n, nx.toNat + ny.toNat = n + 1 := ⟨nx.toNat + ny.toNat - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel] at inv htop ⊢
  generalize tx.toNat * (n + 1) = zb at inv ⊢
  have hp : 2^(32*(n+1)) = 2^(32*n) * 2^32 := by rw [Nat.mul_succ, Nat.pow_add]
  have hv := inv.value
  have hcr : s.cr.toNat < 2^32 := by
    rw [← hv, hp] at htop
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) htop)
  refine ⟨hcr, ?_, ?_⟩
  · have e : ∀ w : U32, value (fun i => store s.z (zb + n) w (zb + i)) n =
        value (fun i => s.z (zb + i)) n :=
      fun w => value_congr (fun i hi => store_other _ _ _ (by omega))
    rw [value_succ, ← hv, store_same, narrow_toNat, Nat.mod_eq_of_lt hcr, e]
  · intro i hi
    rw [store_other _ _ _ (by omega)]
    exact inv.frame i (by omega)

/-- **Carry, one thread, columns of a product.** If the columns in `c` are
    the columns of the product of operand `tx` of `x` (`nx` limbs) and
    operand `tx` of `y` (`ny` limbs), the final `cr` is below `2^32` and the
    `nx+ny` limbs `z[tx*nz : (tx+1)*nz]` after the thread decode to exactly
    that product; no other cell of `z` changes. -/
theorem thread_product (tx ty : U32) (z c x y : Buf) (nx ny jobs : U32)
    (hty : ty = 0) (htx : tx.toNat < jobs.toNat)
    (h1 : 1 ≤ nx.toNat + ny.toNat)
    (hc : 3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + (nx.toNat + ny.toNat - 1)) ≤ 2^32)
    (hcols : ∀ k, k < nx.toNat + ny.toNat - 1 →
      column c (3 * (tx.toNat * (nx.toNat + ny.toNat - 1))) k =
        colSum (job x tx.toNat nx.toNat) (job y tx.toNat ny.toNat) nx.toNat ny.toNat k) :
    (final tx z c nx ny).cr.toNat < 2^32 ∧
    decode (cells (thread tx ty z c nx ny jobs) (tx.toNat * (nx.toNat + ny.toNat))
        (nx.toNat + ny.toNat)) =
      value (job x tx.toNat nx.toNat) nx.toNat * value (job y tx.toNat ny.toNat) ny.toNat ∧
    (∀ i, i < tx.toNat * (nx.toNat + ny.toNat) ∨
        tx.toNat * (nx.toNat + ny.toNat) + (nx.toNat + ny.toNat) ≤ i →
      thread tx ty z c nx ny jobs i = z i) := by
  have hsum : sum (nx.toNat + ny.toNat - 1)
      (fun k => column c (3 * (tx.toNat * (nx.toNat + ny.toNat - 1))) k * 2^(32*k)) =
      value (job x tx.toNat nx.toNat) nx.toNat * value (job y tx.toNat ny.toNat) ny.toNat := by
    rw [← colSum_product]
    exact sum_congr (fun k hk => by rw [hcols k hk])
  have hm : min nx.toNat ny.toNat ≤ 2^32 := by have := nx.isLt; omega
  obtain ⟨a, b, f⟩ := thread_value tx ty z c nx ny jobs (min nx.toNat ny.toNat) hty htx h1 hc hm
    (fun k hk => by rw [hcols k hk]; exact colSum_le _ _ _ _ _)
    (by rw [hsum]; exact product_lt _ _ _ _)
  exact ⟨a, by rw [decode_cells, b, hsum], f⟩

end Arith.Mul.Carry
