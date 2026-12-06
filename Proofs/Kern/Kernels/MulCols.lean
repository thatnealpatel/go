import Proofs.Kern.Kernels.Basic

/-! End-to-end theorems for the `MulCols` kernel
(`src/math/big/_gen/kernels/mulcols.go`, contract in `mulcols_test.go`). -/
namespace Kern.MulCols
open Ptx Ast.MulCols Arith.Mul

/-- Thread `(tx, ty)` has work: job `ty < jobs`, column `tx < nc = nx+ny-1`. -/
def Active (tx ty nx ny jobs : U32) : Prop :=
  ty.toNat < jobs.toNat ∧ tx.toNat < nx.toNat + ny.toNat - 1

/-- Cells a thread loads: `x[ty*nx + i]` and `y[ty*ny + (tx-i)]` for the
    indices `i` of column `tx` (`i < nx`, `i ≤ tx`, `tx - i < ny`). -/
def Reads (env : BufEnv) (tx ty nx ny jobs : U32) (a : Addr) : Prop :=
  Active tx ty nx ny jobs ∧ ∃ i : Nat, i < nx.toNat ∧ i ≤ tx.toNat ∧ tx.toNat - i < ny.toNat ∧
    (a = env.addr «x» (BitVec.ofNat 32 (ty.toNat * nx.toNat + i)) ∨
     a = env.addr «y» (BitVec.ofNat 32 (ty.toNat * ny.toNat + (tx.toNat - i))))

/-- Cells a thread stores: `z[3*(ty*nc + tx) + r]`, `r < 3`. -/
def Writes (env : BufEnv) (tx ty nx ny jobs : U32) (a : Addr) : Prop :=
  Active tx ty nx ny jobs ∧ ∃ r : Nat, r < 3 ∧
    a = env.addr «z» (BitVec.ofNat 32 (3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + r))

/-- The documented contract, as far as it is used: valid buffers, `nx + ny ≥ 1`
    (the contract has `nx, ny ≥ 1`), `x`, `y`, `z` of at least `jobs*nx`,
    `jobs*ny`, `3*jobs*nc` cells, and `z` of at most `2^32` cells. -/
structure Contract (env : BufEnv) (nx ny jobs : U32) : Prop where
  valid : env.Valid 3
  pos : 1 ≤ nx.toNat + ny.toNat
  lenx : jobs.toNat * nx.toNat ≤ env.len «x»
  leny : jobs.toNat * ny.toNat ≤ env.len «y»
  lenz : 3 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) ≤ env.len «z»
  bz : env.len «z» ≤ 2^32

/-- The state at the entry of thread `(cx, cy)`. -/
def Entry (cx cy cnx cny cjobs : U32) (m : Memory) (σ : State) : Prop :=
  σ.v32 «tx» = cx ∧ σ.v32 «ty» = cy ∧ σ.v32 «nx» = cnx ∧ σ.v32 «ny» = cny ∧
  σ.v32 «jobs» = cjobs ∧ σ.mem = m

/-! ### Index facts of a working thread -/

section
variable {env : BufEnv} {cx cy cnx cny cjobs : U32}

/-- With a job to do, `nx + ny` does not wrap, so `nc` is exact. -/
private theorem nc_exact (c : Contract env cnx cny cjobs) (hty : cy.toNat < cjobs.toNat) :
    (cnx + cny - 1).toNat = cnx.toNat + cny.toNat - 1 := by
  have h := Nat.le_mul_of_pos_left (cnx.toNat + cny.toNat - 1) (show 0 < cjobs.toNat by omega)
  have := c.lenz
  have := c.bz
  exact MulCols.nc_toNat cnx cny c.pos (by omega)

/-- The kernel's two guards are `Active`. -/
theorem active_iff (c : Contract env cnx cny cjobs) :
    (cy.toNat < cjobs.toNat ∧ cx.toNat < (cnx + cny - 1).toNat) ↔ Active cx cy cnx cny cjobs :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, nc_exact c h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, nc_exact c h1 ▸ h2⟩⟩

private theorem lo_le_hi (act : Active cx cy cnx cny cjobs) :
    (MulCols.lo cx cny).toNat ≤ (MulCols.hi cx cnx).toNat := by
  have := cx.isLt
  have := cnx.isLt
  have := act.2
  rw [MulCols.lo_toNat cx cny (by omega), MulCols.hi_toNat]
  omega

/-- Iteration `j` of the loop: both loads are in bounds and in `Reads`. -/
private theorem loads (c : Contract env cnx cny cjobs) (act : Active cx cy cnx cny cjobs)
    {j : Nat} (h1 : (MulCols.lo cx cny).toNat ≤ j) (h2 : j < (MulCols.hi cx cnx).toNat) :
    (cy * cnx + BitVec.ofNat 32 j).toNat < env.len «x» ∧
    Reads env cx cy cnx cny cjobs (env.addr «x» (cy * cnx + BitVec.ofNat 32 j)) ∧
    (cy * cny + cx - BitVec.ofNat 32 j).toNat < env.len «y» ∧
    Reads env cx cy cnx cny cjobs (env.addr «y» (cy * cny + cx - BitVec.ofNat 32 j)) := by
  obtain ⟨hnc, ⟨_, hx⟩, ⟨_, hy⟩, _⟩ := MulCols.contract cx cy cnx cny cjobs _ _ _
    c.lenx c.leny c.lenz c.bz act.1 act.2
  obtain ⟨hb, _⟩ := MulCols.in_bounds cx cy cnx cny cjobs _ _ _ c.lenx c.leny c.lenz c.bz
    act.1 act.2
  have := act.2
  obtain ⟨ex, i1, ey, i2, i3⟩ := MulCols.loop_cells cx cy cnx cny j (by omega) hx hy h1 h2
  exact ⟨(hb j h1 h2).1, ⟨act, j, i1, i3, i2, .inl (by rw [eq_ofNat ex])⟩,
    (hb j h1 h2).2, ⟨act, j, i1, i3, i2, .inr (by rw [eq_ofNat ey])⟩⟩

/-- The three stores are in bounds and in `Writes`. -/
private theorem stores (c : Contract env cnx cny cjobs) (act : Active cx cy cnx cny cjobs) :
    ((MulCols.zi cx cy cnx cny).toNat < env.len «z» ∧
      Writes env cx cy cnx cny cjobs (env.addr «z» (MulCols.zi cx cy cnx cny))) ∧
    ((MulCols.zi cx cy cnx cny + 1).toNat < env.len «z» ∧
      Writes env cx cy cnx cny cjobs (env.addr «z» (MulCols.zi cx cy cnx cny + 1))) ∧
    ((MulCols.zi cx cy cnx cny + 1 + 1).toNat < env.len «z» ∧
      Writes env cx cy cnx cny cjobs (env.addr «z» (MulCols.zi cx cy cnx cny + 1 + 1))) := by
  obtain ⟨hnc, _, _, hz⟩ := MulCols.contract cx cy cnx cny cjobs _ _ _
    c.lenx c.leny c.lenz c.bz act.1 act.2
  have := c.bz
  obtain ⟨z0, z1, z2⟩ := MulCols.zi_toNat cx cy cnx cny c.pos hnc (by omega)
  exact ⟨⟨by omega, act, 0, by omega, by rw [eq_ofNat z0, Nat.add_zero]⟩,
    ⟨by omega, act, 1, by omega, by rw [eq_ofNat z1]⟩,
    ⟨by omega, act, 2, by omega, by rw [eq_ofNat z2]⟩⟩

/-- The memory after the three stores of a working thread is the model's
    `thread` on the buffers of the initial memory. -/
private theorem result_active (c : Contract env cnx cny cjobs)
    (act : Active cx cy cnx cny cjobs) (m : Memory) :
    Result env «z» (Writes env cx cy cnx cny cjobs) m
      (MulCols.thread cx cy (buf env m «z») (buf env m «x») (buf env m «y») cnx cny cjobs)
      (update (update (update m
        (env.addr «z» (MulCols.zi cx cy cnx cny))
          (MulCols.words (MulCols.acc cx cy (buf env m «x») (buf env m «y») cnx cny)).1)
        (env.addr «z» (MulCols.zi cx cy cnx cny + 1))
          (MulCols.words (MulCols.acc cx cy (buf env m «x») (buf env m «y») cnx cny)).2.1)
        (env.addr «z» (MulCols.zi cx cy cnx cny + 1 + 1))
          (MulCols.words (MulCols.acc cx cy (buf env m «x») (buf env m «y») cnx cny)).2.2) := by
  obtain ⟨⟨k0, w0⟩, ⟨k1, w1⟩, ⟨k2, w2⟩⟩ := stores c act
  rw [MulCols.thread_active _ _ _ _ _ _ _ _ act.1 ((active_iff c).mpr act).2]
  exact (((Result.init env «z» _ m).store c.valid (by decide) k0 w0 _).store c.valid (by decide)
    k1 w1 _).store c.valid (by decide) k2 w2 _

end

/-! ### The body -/

/-- `kexec` with the variable names of this kernel. -/
local syntax "mexec" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| mexec [$ls,*]) => `(tactic| kexec [«tx», «ty», «nx», «ny», «jobs», «nc», «lo»,
      «hi», «xb», «yb», «xi», «yi», «zi», «xv», «yv», «w», «i», «p», «q», «a0», «a1», «x», «y»,
      «z», $ls,*])

/-- Inside a working thread: the fixed variables, the loop bounds, the
    accumulators and the memory. -/
private def St (cx cy cnx cny : U32) (m : Memory) (vlo vhi : U32) (a : U64 × U64)
    (σ : State) : Prop :=
  σ.v32 «tx» = cx ∧ σ.v32 «ty» = cy ∧ σ.v32 «nx» = cnx ∧ σ.v32 «ny» = cny ∧
  σ.v32 «nc» = cnx + cny - 1 ∧ σ.v32 «lo» = vlo ∧ σ.v32 «hi» = vhi ∧
  σ.v64 «a0» = a.1 ∧ σ.v64 «a1» = a.2 ∧ σ.mem = m

/-- The accumulators after the iterations `lo, …, j-1`, in the model. -/
private def accAt (env : BufEnv) (cx cy cnx cny : U32) (m : Memory) (j : Nat) : U64 × U64 :=
  iter (fun k => MulCols.body (buf env m «x») (buf env m «y») (cy * cnx) (cy * cny + cx)
    (BitVec.ofNat 32 k)) (MulCols.lo cx cny).toNat (j - (MulCols.lo cx cny).toNat) (0, 0)

/-- Loop invariant at the test with counter `j`. -/
private def Inv (env : BufEnv) (cx cy cnx cny : U32) (m : Memory) (j : Nat) (σ : State) : Prop :=
  St cx cy cnx cny m (MulCols.lo cx cny) (MulCols.hi cx cnx) (accAt env cx cy cnx cny m j) σ ∧
  σ.v32 «xb» = cy * cnx ∧ σ.v32 «yb» = cy * cny + cx ∧ (σ.v32 «i»).toNat = j ∧
  (MulCols.lo cx cny).toNat ≤ j ∧ j ≤ (MulCols.hi cx cnx).toNat

/-- One iteration of the model on the cells of the memory. -/
private theorem accAt_succ (env : BufEnv) (cx cy cnx cny : U32) (m : Memory) {j : Nat}
    (h : (MulCols.lo cx cny).toNat ≤ j) :
    accAt env cx cy cnx cny m (j + 1) =
      ((accAt env cx cy cnx cny m j).1 +
        ((m (env.addr «x» (cy * cnx + BitVec.ofNat 32 j))).setWidth 64 *
          (m (env.addr «y» (cy * cny + cx - BitVec.ofNat 32 j))).setWidth 64 &&& 4294967295),
       (accAt env cx cy cnx cny m j).2 +
        ((m (env.addr «x» (cy * cnx + BitVec.ofNat 32 j))).setWidth 64 *
          (m (env.addr «y» (cy * cny + cx - BitVec.ofNat 32 j))).setWidth 64) >>> 32) := by
  unfold accAt
  rw [show j + 1 - (MulCols.lo cx cny).toNat = (j - (MulCols.lo cx cny).toNat) + 1 by omega,
    iter_succ, Nat.add_sub_cancel' h]
  simp only [MulCols.body, buf_toNat]

private theorem accAt_lo (env : BufEnv) (cx cy cnx cny : U32) (m : Memory) :
    accAt env cx cy cnx cny m (MulCols.lo cx cny).toNat = (0, 0) := by
  unfold accAt
  rw [Nat.sub_self]
  rfl

/-- After the last iteration the accumulators are the model's `acc`. -/
private theorem accAt_hi (env : BufEnv) (cx cy cnx cny : U32) (m : Memory) :
    accAt env cx cy cnx cny m (MulCols.hi cx cnx).toNat =
      MulCols.acc cx cy (buf env m «x») (buf env m «y») cnx cny := by
  unfold accAt MulCols.acc
  rw [loop_eq_iter]

theorem body_triple (env : BufEnv) (cx cy cnx cny cjobs : U32) (m : Memory)
    (c : Contract env cnx cny cjobs) :
    Triple env (Reads env cx cy cnx cny cjobs) (Writes env cx cy cnx cny cjobs)
      (Entry cx cy cnx cny cjobs m) body
      (fun σ => Result env «z» (Writes env cx cy cnx cny cjobs) m
        (MulCols.thread cx cy (buf env m «z») (buf env m «x») (buf env m «y») cnx cny cjobs)
        σ.mem) := by
  refine Triple.of_wp fun σ ⟨h0, h1, h2, h3, h4, hm⟩ => ?_
  unfold body
  mexec [h0, h1, h2, h3, h4, hm]
  simp only [Wp.ifThen_iff]
  mexec [h0, h1, h2, h3, h4, hm]
  refine ⟨fun hty => ⟨fun htx => ?_, fun htx => ?_⟩, fun hty => ?_⟩
  · -- a working thread
    have act := (active_iff c).mp ⟨hty, htx⟩
    -- `lo`
    refine Wp.mono (Q := St cx cy cnx cny m (MulCols.lo cx cny) 0 (0, 0)) ?_ (fun σ₁ s₁ => ?_)
    · simp only [Wp.ifThen_iff]
      mexec [h0, h1, h2, h3, h4, hm, St, MulCols.lo]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [h, ↓reduceIte]
    · obtain ⟨e0, e1, e2, e3, e5, e6, e7, ea0, ea1, em⟩ := s₁
      mexec [e0, e1, e2, e3, e5, e6, e7, ea0, ea1, em]
      -- `hi`
      refine Wp.mono (Q := St cx cy cnx cny m (MulCols.lo cx cny) (MulCols.hi cx cnx) (0, 0)) ?_
        (fun σ₂ s₂ => ?_)
      · simp only [Wp.ifThen_iff]
        mexec [e0, e1, e2, e3, e5, e6, e7, ea0, ea1, em, St, MulCols.hi]
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [h, ↓reduceIte]
      · obtain ⟨e0, e1, e2, e3, e5, e6, e7, ea0, ea1, em⟩ := s₂
        mexec [e0, e1, e2, e3, e5, e6, e7, ea0, ea1, em]
        refine Wp.count (Inv env cx cy cnx cny m) (MulCols.hi cx cnx).toNat ?_ ?_ ?_ ?_
        · -- the invariant holds at the first test
          mexec [e0, e1, e2, e3, e5, e6, e7, ea0, ea1, em, Inv, St]
          rw [accAt_lo]
          exact ⟨⟨rfl, rfl⟩, Nat.le_refl _, lo_le_hi act⟩
        · -- the counter and the bound
          intro j σ ⟨⟨_, _, _, _, _, _, f7, _⟩, _, _, fi, _⟩
          exact ⟨fi, by rw [Opd.eval_var32, f7]⟩
        · -- one iteration
          intro j hj σ ⟨⟨f0, f1, f2, f3, f5, f6, f7, fa0, fa1, fm⟩, fxb, fyb, fi, hlo, hhi⟩
          have fi' := eq_ofNat fi
          mexec [f0, f1, f2, f3, f5, f6, f7, fa0, fa1, fm, fxb, fyb, fi', Inv, St]
          obtain ⟨b1, r1, b2, r2⟩ := loads c act hlo hj
          have hi1 : (BitVec.ofNat 32 j + 1 : U32).toNat = j + 1 := by
            have := (MulCols.hi cx cnx).isLt
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
            omega
          rw [accAt_succ _ _ _ _ _ _ hlo]
          exact ⟨b1, r1, b2, r2, ⟨rfl, rfl⟩, hi1, by omega, by omega⟩
        · -- after the loop
          intro j σ ⟨⟨f0, f1, f2, f3, f5, f6, f7, fa0, fa1, fm⟩, fxb, fyb, fi, hlo, hhi⟩ hn
          obtain rfl : j = (MulCols.hi cx cnx).toNat := by omega
          rw [accAt_hi] at fa0 fa1
          mexec [f0, f1, f2, f3, f5, f6, f7, fa0, fa1, fm, fxb, fyb]
          obtain ⟨⟨k0, w0⟩, ⟨k1, w1⟩, ⟨k2, w2⟩⟩ := stores c act
          exact ⟨k0, w0, k1, w1, k2, w2, result_active c act m⟩
  · -- `tx` is not a column
    rw [MulCols.thread_idle _ _ _ _ _ _ _ _ (fun h => htx h.2)]
    exact Result.init env «z» _ m
  · -- `ty` is not a job
    rw [MulCols.thread_idle _ _ _ _ _ _ _ _ (fun h => hty h.1)]
    exact Result.init env «z» _ m

/-! ### What the result memory holds -/

section
variable {env : BufEnv} {tx ty nx ny jobs : U32}

/-- The cells of `Writes` are in-bounds cells of `z` with exact indices. -/
private theorem zcell (c : Contract env nx ny jobs) (act : Active tx ty nx ny jobs) {r : Nat}
    (hr : r < 3) :
    (BitVec.ofNat 32 (3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + r)).toNat =
      3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + r ∧
    3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + r < env.len «z» := by
  obtain ⟨_, _, _, hz⟩ := MulCols.contract tx ty nx ny jobs _ _ _
    c.lenx c.leny c.lenz c.bz act.1 act.2
  have := c.bz
  exact ⟨toNat_ofNat_lt (by omega), by omega⟩

/-- The cells of `Reads` are in-bounds cells of `x` or of `y`. -/
private theorem rcell (c : Contract env nx ny jobs) {a : Addr}
    (h : Reads env tx ty nx ny jobs a) :
    (∃ i : U32, i.toNat < env.len «x» ∧ a = env.addr «x» i) ∨
    (∃ i : U32, i.toNat < env.len «y» ∧ a = env.addr «y» i) := by
  obtain ⟨act, i, i1, i2, i3, h⟩ := h
  obtain ⟨_, ⟨hx, hx'⟩, ⟨hy, hy'⟩, _⟩ := MulCols.contract tx ty nx ny jobs _ _ _
    c.lenx c.leny c.lenz c.bz act.1 act.2
  rcases h with h | h
  · exact .inl ⟨_, by rw [toNat_ofNat_lt (by omega)]; omega, h⟩
  · exact .inr ⟨_, by rw [toNat_ofNat_lt (by omega)]; omega, h⟩

/-- In the memory `m'` that a working thread leaves from `m`, the three
    cells `z[3*(ty*nc+tx) ..+3]` decode to column `tx` of the product of
    operands `ty` of `x` and `y` in `m`: `Σ x_ty[i]·y_ty[tx-i]`, exactly
    (`Arith.Mul.Summary.mulcols_thread_contract`). -/
theorem column_of_result (c : Contract env nx ny jobs) (act : Active tx ty nx ny jobs)
    {m m' : Memory}
    (h : Result env «z» (Writes env tx ty nx ny jobs) m
      (MulCols.thread tx ty (buf env m «z») (buf env m «x») (buf env m «y») nx ny jobs) m') :
    decode (cells (buf env m' «z») (3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat)) 3) =
      colSum (job (buf env m «x») ty.toNat nx.toNat) (job (buf env m «y») ty.toNat ny.toNat)
        nx.toNat ny.toNat tx.toNat := by
  have cell : ∀ r, r < 3 →
      buf env m' «z» (3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + r) =
      MulCols.thread tx ty (buf env m «z») (buf env m «x») (buf env m «y») nx ny jobs
        (3 * (ty.toNat * (nx.toNat + ny.toNat - 1) + tx.toNat) + r) := by
    intro r hr
    obtain ⟨e, lt⟩ := zcell c act hr
    have := h.cells (BitVec.ofNat 32 _) (by rw [e]; exact lt)
    rwa [e] at this
  obtain ⟨hv, _⟩ := Summary.mulcols_thread_contract tx ty (buf env m «z») (buf env m «x»)
    (buf env m «y») nx ny jobs _ c.lenz c.bz act.1 act.2
  rw [decode_cells3, ← Nat.add_zero (3 * _), cell 0 (by omega), cell 1 (by omega),
    cell 2 (by omega)]
  exact hv

/-- **Source level, value.** A working thread leaves its column in its
    three cells of `z` and changes nothing outside `Writes`. -/
theorem body_column (env : BufEnv) (cx cy cnx cny cjobs : U32) (m : Memory)
    (c : Contract env cnx cny cjobs) (act : Active cx cy cnx cny cjobs) :
    Triple env (Reads env cx cy cnx cny cjobs) (Writes env cx cy cnx cny cjobs)
      (Entry cx cy cnx cny cjobs m) body
      (fun σ =>
        decode (cells (buf env σ.mem «z»)
            (3 * (cy.toNat * (cnx.toNat + cny.toNat - 1) + cx.toNat)) 3) =
          colSum (job (buf env m «x») cy.toNat cnx.toNat) (job (buf env m «y») cy.toNat cny.toNat)
            cnx.toNat cny.toNat cx.toNat ∧
        ∀ a, ¬ Writes env cx cy cnx cny cjobs a → σ.mem a = m a) :=
  (body_triple env cx cy cnx cny cjobs m c).post
    (fun _ h => ⟨column_of_result c act h, h.frame⟩)

/-- **Source level, idle.** A thread without work (`ty ≥ jobs` or
    `tx ≥ nc`) loads nothing, stores nothing and leaves the memory as it was. -/
theorem body_idle (env : BufEnv) (cx cy cnx cny cjobs : U32) (m : Memory)
    (c : Contract env cnx cny cjobs) (idle : ¬ Active cx cy cnx cny cjobs) :
    Triple env (fun _ => False) (fun _ => False) (Entry cx cy cnx cny cjobs m) body
      (fun σ => σ.mem = m) :=
  ((body_triple env cx cy cnx cny cjobs m c).mono (fun _ h => idle h.1)
    (fun _ h => idle h.1)).post (fun _ h => funext fun a => h.frame a (fun hw => idle hw.1))

end

/-! ### The launch -/

/-- Every thread is passed the scalars `nx`, `ny`, `jobs` (parameters 3, 4
    and 5, after the three buffers). -/
structure Params (cfg : Nat → Config) (N : Nat) (nx ny jobs : U32) : Prop where
  nx : ∀ i, i < N → (cfg i).param32 3 = nx
  ny : ∀ i, i < N → (cfg i).param32 4 = ny
  jobs : ∀ i, i < N → (cfg i).param32 5 = jobs

/-- The launch covers the work: every column of every job has a thread. -/
def Covers (cfg : Nat → Config) (N : Nat) (nx ny jobs : U32) : Prop :=
  ∀ j k, j < jobs.toNat → k < nx.toNat + ny.toNat - 1 →
    ∃ i, i < N ∧ (cfg i).ty.toNat = j ∧ (cfg i).tx.toNat = k

section
variable {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread} {nx ny jobs : U32}

/-- Footprints and result of thread `i` of a launch. -/
private abbrev R (env : BufEnv) (cfg : Nat → Config) (nx ny jobs : U32) (i : Nat) :=
  Reads env (cfg i).tx (cfg i).ty nx ny jobs
private abbrev W (env : BufEnv) (cfg : Nat → Config) (nx ny jobs : U32) (i : Nat) :=
  Writes env (cfg i).tx (cfg i).ty nx ny jobs
private abbrev Q (env : BufEnv) (cfg : Nat → Config) (nx ny jobs : U32) (m : Memory) (i : Nat)
    (m' : Memory) :=
  Result env «z» (W env cfg nx ny jobs i) m
    (MulCols.thread (cfg i).tx (cfg i).ty (buf env m «z») (buf env m «x») (buf env m «y»)
      nx ny jobs) m'

/-- Each thread alone, from the entry state of the launch: `body_triple`. -/
private theorem alone (c : Contract env nx ny jobs) (p : Params cfg N nx ny jobs) (i : Nat)
    (hi : i < N) :
    kernel.Alone env cfg L₀ (R env cfg nx ny jobs) (W env cfg nx ny jobs)
      (Q env cfg nx ny jobs L₀.mem) i :=
  Kernel.Alone.of_triple (R := R env cfg nx ny jobs) (W := W env cfg nx ny jobs)
    (Q := Q env cfg nx ny jobs L₀.mem)
    (body_triple env (cfg i).tx (cfg i).ty nx ny jobs L₀.mem c)
    ⟨rfl, rfl, p.nx i hi, p.ny i hi, p.jobs i hi, rfl⟩

/-- No thread stores a cell that another thread loads or stores: `z` is
    apart from `x` and `y`, and different working threads own different
    cells of `z`. -/
private theorem disjoint (c : Contract env nx ny jobs) (zx : env.Apart «z» «x»)
    (zy : env.Apart «z» «y») (d : Distinct cfg N) :
    Disjoint N (R env cfg nx ny jobs) (W env cfg nx ny jobs) := by
  intro i j hi hj hij a ⟨acti, r, hr, ha⟩
  obtain ⟨e, lt⟩ := zcell c acti hr
  refine ⟨fun hread => ?_, fun ⟨actj, r', hr', ha'⟩ => ?_⟩
  · rcases rcell c hread with ⟨k, hk, hx⟩ | ⟨k, hk, hy⟩
    · exact zx _ k (by rw [e]; exact lt) hk (ha.symm.trans hx)
    · exact zy _ k (by rw [e]; exact lt) hk (ha.symm.trans hy)
  · obtain ⟨e', lt'⟩ := zcell c actj hr'
    have h := congrArg BitVec.toNat (env.addr_inj c.valid (b := «z») (by decide)
      (by rw [e]; exact lt) (by rw [e']; exact lt') (ha.symm.trans ha'))
    rw [e, e'] at h
    obtain ⟨hy, hx, _⟩ := MulCols.cells_disjoint acti.2 actj.2 hr hr' h
    exact d i j hi hj hij ⟨BitVec.eq_of_toNat_eq hx, BitVec.eq_of_toNat_eq hy⟩

/-- **Launch level.** Take a launch of the generated PTX of `MulCols` under
    the contract, with `z` apart from `x` and `y` and threads of pairwise
    different coordinates. After every complete interleaving, for every
    working thread (`ty < jobs`, `tx < nc`) the three cells
    `z[3*(ty*nc+tx) ..+3]` decode to column `tx` of the product of
    operands `ty` of `x` and `y` in the initial memory, and no cell outside
    the threads' `Writes` has changed. -/
theorem launch (ready : kernel.Ready env cfg N L₀) (c : Contract env nx ny jobs)
    (p : Params cfg N nx ny jobs) (zx : env.Apart «z» «x») (zy : env.Apart «z» «y»)
    (d : Distinct cfg N) {steps : Nat} {L : Launch Thread}
    (h : LSteps (kernel.threads cfg) N steps L₀ L)
    (done : ∀ i, i < N → (L.thr i).halted = true) :
    (∀ i, i < N → Active (cfg i).tx (cfg i).ty nx ny jobs →
      decode (cells (buf env L.mem «z»)
          (3 * ((cfg i).ty.toNat * (nx.toNat + ny.toNat - 1) + (cfg i).tx.toNat)) 3) =
        colSum (job (buf env L₀.mem «x») (cfg i).ty.toNat nx.toNat)
          (job (buf env L₀.mem «y») (cfg i).ty.toNat ny.toNat) nx.toNat ny.toNat
          (cfg i).tx.toNat) ∧
    (∀ a, (∀ i, i < N → ¬ Writes env (cfg i).tx (cfg i).ty nx ny jobs a) → L.mem a = L₀.mem a) := by
  obtain ⟨_, hl⟩ := kernel.launch (by decide) ready (fun i hi => alone c p i hi)
    (disjoint c zx zy d)
  obtain ⟨hres, hframe⟩ := (hl h).2.2 done
  refine ⟨fun i hi act => ?_, hframe⟩
  obtain ⟨m', hm', hagree⟩ := hres i hi
  rw [cells_congr (z' := buf env m' «z») (fun r hr => hagree _ (.inr ⟨act, r, hr, rfl⟩))]
  exact column_of_result c act hm'

/-- With a thread for every column of every job, every column is computed. -/
theorem launch_columns (ready : kernel.Ready env cfg N L₀) (c : Contract env nx ny jobs)
    (p : Params cfg N nx ny jobs) (zx : env.Apart «z» «x») (zy : env.Apart «z» «y»)
    (d : Distinct cfg N) (cov : Covers cfg N nx ny jobs) {steps : Nat} {L : Launch Thread}
    (h : LSteps (kernel.threads cfg) N steps L₀ L)
    (done : ∀ i, i < N → (L.thr i).halted = true) (j k : Nat) (hj : j < jobs.toNat)
    (hk : k < nx.toNat + ny.toNat - 1) :
    decode (cells (buf env L.mem «z») (3 * (j * (nx.toNat + ny.toNat - 1) + k)) 3) =
      colSum (job (buf env L₀.mem «x») j nx.toNat) (job (buf env L₀.mem «y») j ny.toNat)
        nx.toNat ny.toNat k := by
  obtain ⟨i, hi, rfl, rfl⟩ := cov j k hj hk
  exact (launch ready c p zx zy d h done).1 i hi ⟨hj, hk⟩

/-- Under the same hypotheses no interleaving gets stuck or runs forever:
    the number of steps is bounded, and every reachable state of the launch
    is complete or can take a step. -/
theorem launch_progress (ready : kernel.Ready env cfg N L₀) (c : Contract env nx ny jobs)
    (p : Params cfg N nx ny jobs) (zx : env.Apart «z» «x») (zy : env.Apart «z» «y»)
    (d : Distinct cfg N) :
    ∃ bound, ∀ {n : Nat} {L : Launch Thread}, LSteps (kernel.threads cfg) N n L₀ L →
      n ≤ bound ∧
      ((∀ i, i < N → (L.thr i).halted = true) ∨ ∃ L', LStep (kernel.threads cfg) N L L') := by
  obtain ⟨b, hl⟩ := kernel.launch (by decide) ready (fun i hi => alone c p i hi)
    (disjoint c zx zy d)
  exact ⟨b, fun h => ⟨(hl h).1, (hl h).2.1⟩⟩

/-- A complete interleaving exists, so `launch` is about something. -/
theorem launch_complete (ready : kernel.Ready env cfg N L₀) (c : Contract env nx ny jobs)
    (p : Params cfg N nx ny jobs) (zx : env.Apart «z» «x») (zy : env.Apart «z» «y»)
    (d : Distinct cfg N) :
    ∃ steps L, LSteps (kernel.threads cfg) N steps L₀ L ∧
      ∀ i, i < N → (L.thr i).halted = true := by
  obtain ⟨_, hl⟩ := launch_progress ready c p zx zy d
  exact exists_complete (done := fun L : Launch Thread => ∀ i, i < N → (L.thr i).halted = true) hl

end

/-! ### The compiler's output -/

theorem mem_registry : kernel ∈ registry := by simp [registry]

/-- A successful compilation under the name `MulCols` has this syntax tree's
    Go spelling as its source and the rendering of its lowering as its
    target, so the theorems above are about the compiler's output. -/
theorem compiled {source target : ByteArray}
    (h : compileKern "MulCols" source = some target) :
    source = canonicalGo kernel ∧ target = canonicalPtx kernel := by
  obtain ⟨k, hk, hname, -, hs, ht, -⟩ := compileKern_sound h
  have e := lookup_complete hk
  rw [hname, show lookup "MulCols" = some kernel from lookup_complete mem_registry] at e
  cases e
  exact ⟨hs, ht⟩

/-- **Endpoint.** `launch` for the bytes of the compiler: a source accepted
    under the name `MulCols` is the Go spelling of a kernel `k`, the target
    is the PTX rendering of its lowering, and every complete interleaving
    of a launch of that lowering computes the columns. -/
theorem compiled_launch {source target : ByteArray}
    (hc : compileKern "MulCols" source = some target) :
    ∃ k : Kernel, source = canonicalGo k ∧ target = canonicalPtx k ∧
      ∀ {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread} {nx ny jobs : U32},
        k.Ready env cfg N L₀ → Contract env nx ny jobs → Params cfg N nx ny jobs →
        env.Apart «z» «x» → env.Apart «z» «y» → Distinct cfg N →
        ∀ {steps : Nat} {L : Launch Thread}, LSteps (k.threads cfg) N steps L₀ L →
        (∀ i, i < N → (L.thr i).halted = true) →
        (∀ i, i < N → Active (cfg i).tx (cfg i).ty nx ny jobs →
          decode (cells (buf env L.mem «z»)
              (3 * ((cfg i).ty.toNat * (nx.toNat + ny.toNat - 1) + (cfg i).tx.toNat)) 3) =
            colSum (job (buf env L₀.mem «x») (cfg i).ty.toNat nx.toNat)
              (job (buf env L₀.mem «y») (cfg i).ty.toNat ny.toNat) nx.toNat ny.toNat
              (cfg i).tx.toNat) ∧
        (∀ a, (∀ i, i < N → ¬ Writes env (cfg i).tx (cfg i).ty nx ny jobs a) →
          L.mem a = L₀.mem a) :=
  ⟨kernel, (compiled hc).1, (compiled hc).2,
    fun ready c p zx zy d _ _ h done => launch ready c p zx zy d h done⟩

end Kern.MulCols
