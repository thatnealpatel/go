import Proofs.Arith.Mul.Carry

/-! `MulCols` followed by `Carry` computes the product.

`mul_correct` takes any column buffer whose cells for job `j` are what the
`MulCols` threads of that job store. How a launch produces such a buffer
(scheduling, disjoint writes of different threads) is not modeled here;
`runJob` is one sequential schedule of the job's threads, showing that the
hypothesis is satisfiable and giving the closed statement `pipeline`. -/
namespace Arith.Mul

/-- The three cells a working `MulCols` thread stores do not depend on the
    previous contents of `z`. -/
theorem MulCols.thread_cells_indep (tx ty : U32) (z z0 x y : Buf) (nx ny jobs : U32)
    (hnc : nx.toNat + ny.toNat ≤ 2^32)
    (hty : ty.toNat < jobs.toNat) (htx : tx.toNat < nx.toNat + ny.toNat - 1)
    (hx : ty.toNat * nx.toNat + nx.toNat ≤ 2^32)
    (hy : ty.toNat * ny.toNat + ny.toNat ≤ 2^32)
    (hz : 3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + 2 < 2^32)
    (r : Nat) (hr : r < 3) :
    MulCols.thread tx ty z x y nx ny jobs
        (3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + r) =
      MulCols.thread tx ty z0 x y nx ny jobs
        (3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + r) := by
  obtain ⟨_, ⟨a0, a1, a2⟩, _⟩ := MulCols.thread_spec tx ty z x y nx ny jobs hnc hty htx hx hy hz
  obtain ⟨_, ⟨b0, b1, b2⟩, _⟩ := MulCols.thread_spec tx ty z0 x y nx ny jobs hnc hty htx hx hy hz
  match r, hr with
  | 0, _ => exact a0.trans b0.symm
  | 1, _ => exact a1.trans b1.symm
  | 2, _ => exact a2.trans b2.symm

/-- **MulCols, then Carry.** Let job `j` have operands
    `x[j*nx : (j+1)*nx]` and `y[j*ny : (j+1)*ny]`, and let `c` be a buffer
    whose cells `3*(j*nc+k) + {0,1,2}`, for every column `k < nc`, hold
    what `MulCols` thread `(k, j)` stores there (from any `z0`). Then after
    `Carry` thread `(j, 0)` the `nx+ny` cells `z[j*nz : (j+1)*nz]` decode
    to the product of the two operands, the final carry is below `2^32`,
    and no other cell of `z` changes. -/
theorem mul_correct (j ty : U32) (z c x y : Buf) (nx ny jobs : U32)
    (hty : ty = 0) (hj : j.toNat < jobs.toNat) (h1 : 1 ≤ nx.toNat + ny.toNat)
    (hx : j.toNat * nx.toNat + nx.toNat ≤ 2^32)
    (hy : j.toNat * ny.toNat + ny.toNat ≤ 2^32)
    (hc : 3 * (j.toNat * (nx.toNat + ny.toNat - 1) + (nx.toNat + ny.toNat - 1)) ≤ 2^32)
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
  obtain ⟨_, hnz⟩ := Carry.limbs_fit j.toNat (nx.toNat + ny.toNat) j.isLt h1 hc
  refine Carry.thread_product j ty z c x y nx ny jobs hty hj h1 hc (fun k hk => ?_)
  obtain ⟨z0, h⟩ := hcols k hk
  have ek : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; omega
  have spec := MulCols.thread_spec (BitVec.ofNat 32 k) j z0 x y nx ny jobs (by omega) hj
    (by rw [ek]; exact hk) hx hy (by rw [ek]; omega)
  dsimp only at spec
  rw [ek] at spec
  have h0 : c (3 * (j.toNat * (nx.toNat + ny.toNat - 1) + k)) =
      MulCols.thread (BitVec.ofNat 32 k) j z0 x y nx ny jobs
        (3 * (j.toNat * (nx.toNat + ny.toNat - 1) + k)) := h 0 (by omega)
  have i0 : 3 * (j.toNat * (nx.toNat + ny.toNat - 1)) + 3 * k =
      3 * (j.toNat * (nx.toNat + ny.toNat - 1) + k) := by omega
  unfold Carry.column Carry.col
  rw [i0, ← spec.1, h0, h 1 (by omega), h 2 (by omega)]

/-- The `MulCols` threads of columns `0, …, n-1` of job `j`, run one after
    another on the column buffer `z`. -/
def MulCols.runJob (j : U32) (z x y : Buf) (nx ny jobs : U32) (n : Nat) : Buf :=
  iter (fun k z => MulCols.thread (BitVec.ofNat 32 k) j z x y nx ny jobs) 0 n z

/-- After the first `n` threads of job `j`, the cells of each of these
    columns hold what its thread stores: later threads do not touch them. -/
theorem MulCols.runJob_cells (j : U32) (z x y : Buf) (nx ny jobs : U32)
    (hj : j.toNat < jobs.toNat)
    (hx : j.toNat * nx.toNat + nx.toNat ≤ 2^32)
    (hy : j.toNat * ny.toNat + ny.toNat ≤ 2^32)
    (hc : 3 * (j.toNat * (nx.toNat + ny.toNat - 1) + (nx.toNat + ny.toNat - 1)) ≤ 2^32)
    (n : Nat) (hn : n ≤ nx.toNat + ny.toNat - 1) (k : Nat) (hk : k < n) (r : Nat) (hr : r < 3) :
    MulCols.runJob j z x y nx ny jobs n (3 * (j.toNat * (nx.toNat + ny.toNat - 1) + k) + r) =
      MulCols.thread (BitVec.ofNat 32 k) j z x y nx ny jobs
        (3 * (j.toNat * (nx.toNat + ny.toNat - 1) + k) + r) := by
  have h1 : 1 ≤ nx.toNat + ny.toNat := by omega
  obtain ⟨_, hnz⟩ := Carry.limbs_fit j.toNat (nx.toNat + ny.toNat) j.isLt h1 hc
  induction n with
  | zero => omega
  | succ n ih =>
    have en : (BitVec.ofNat 32 n).toNat = n := by
      rw [BitVec.toNat_ofNat]; omega
    have step : MulCols.runJob j z x y nx ny jobs (n+1) =
        MulCols.thread (BitVec.ofNat 32 n) j (MulCols.runJob j z x y nx ny jobs n)
          x y nx ny jobs := by
      unfold MulCols.runJob
      rw [iter_succ, Nat.zero_add]
    rw [step]
    by_cases e : k = n
    · subst e
      have := MulCols.thread_cells_indep (BitVec.ofNat 32 k) j
        (MulCols.runJob j z x y nx ny jobs k) z x y nx ny jobs (by omega) hj
        (by rw [en]; omega) hx hy (by rw [en]; omega) r hr
      rw [en] at this
      exact this
    · have spec := MulCols.thread_spec (BitVec.ofNat 32 n) j
        (MulCols.runJob j z x y nx ny jobs n) x y nx ny jobs (by omega) hj
        (by rw [en]; omega) hx hy (by rw [en]; omega)
      dsimp only at spec
      rw [en] at spec
      rw [spec.2.2 _ (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)

/-- **MulCols, then Carry, closed form.** Run the `nc` `MulCols` threads of
    job `j` in column order on any column buffer `zc`, then `Carry` thread
    `(j, 0)` on any output buffer `z`: the cells `z[j*nz : (j+1)*nz]`
    decode to the product of the job's operands. Squaring is the case
    `y = x`, `ny = nx`. -/
theorem pipeline (j ty : U32) (z zc x y : Buf) (nx ny jobs : U32)
    (hty : ty = 0) (hj : j.toNat < jobs.toNat) (h1 : 1 ≤ nx.toNat + ny.toNat)
    (hx : j.toNat * nx.toNat + nx.toNat ≤ 2^32)
    (hy : j.toNat * ny.toNat + ny.toNat ≤ 2^32)
    (hc : 3 * (j.toNat * (nx.toNat + ny.toNat - 1) + (nx.toNat + ny.toNat - 1)) ≤ 2^32) :
    decode (cells
        (Carry.thread j ty z
          (MulCols.runJob j zc x y nx ny jobs (nx.toNat + ny.toNat - 1)) nx ny jobs)
        (j.toNat * (nx.toNat + ny.toNat)) (nx.toNat + ny.toNat)) =
      value (job x j.toNat nx.toNat) nx.toNat * value (job y j.toNat ny.toNat) ny.toNat :=
  (mul_correct j ty z _ x y nx ny jobs hty hj h1 hx hy hc (fun k hk =>
    ⟨zc, fun r hr => MulCols.runJob_cells j zc x y nx ny jobs hj hx hy hc _
      (Nat.le_refl _) k hk r hr⟩)).2.1

end Arith.Mul
