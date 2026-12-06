import Proofs.Kern.Kernels.Basic

/-! End-to-end theorems for the `Carry` kernel
(`src/math/big/_gen/kernels/carry.go`, contract in `mulcols_test.go`). -/
namespace Kern.Carry
open Ptx Ast.Carry Arith.Mul

/-- Thread `(tx, ty)` has work: row `ty = 0`, job `tx < jobs`. -/
def Active (tx ty jobs : U32) : Prop := ty = 0 ∧ tx.toNat < jobs.toNat

/-- Cells a thread loads: the three words `c[3*(tx*nc + k) + r]`, `r < 3`,
    of every column `k < nc = nx+ny-1` of job `tx`. -/
def Reads (env : BufEnv) (tx ty nx ny jobs : U32) (a : Addr) : Prop :=
  Active tx ty jobs ∧ ∃ k r : Nat, k < nx.toNat + ny.toNat - 1 ∧ r < 3 ∧
    a = env.addr «c» (BitVec.ofNat 32 (3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k) + r))

/-- Cells a thread stores: the limbs `z[tx*nz + n]`, `n < nz = nx+ny`. -/
def Writes (env : BufEnv) (tx ty nx ny jobs : U32) (a : Addr) : Prop :=
  Active tx ty jobs ∧ ∃ n : Nat, n < nx.toNat + ny.toNat ∧
    a = env.addr «z» (BitVec.ofNat 32 (tx.toNat * (nx.toNat + ny.toNat) + n))

/-- The documented contract, as far as it is used: valid buffers, `nx + ny ≥ 1`
    (the contract has `nx, ny ≥ 1`), `c` of at least `3*jobs*nc` and at most
    `2^32` cells, `z` of at least `jobs*(nx+ny)` cells, and `z` apart from `c`. -/
structure Contract (env : BufEnv) (nx ny jobs : U32) : Prop where
  valid : env.Valid 2
  pos : 1 ≤ nx.toNat + ny.toNat
  lenc : 3 * (jobs.toNat * (nx.toNat + ny.toNat - 1)) ≤ env.len «c»
  bc : env.len «c» ≤ 2^32
  lenz : jobs.toNat * (nx.toNat + ny.toNat) ≤ env.len «z»
  apart : env.Apart «z» «c»

/-- The state at the entry of thread `(cx, cy)`. -/
def Entry (cx cy cnx cny cjobs : U32) (m : Memory) (σ : State) : Prop :=
  σ.v32 «tx» = cx ∧ σ.v32 «ty» = cy ∧ σ.v32 «nx» = cnx ∧ σ.v32 «ny» = cny ∧
  σ.v32 «jobs» = cjobs ∧ σ.mem = m

/-! ### The model's loop on the cells of the memory -/

/-- The model's loop state at the test with counter `j`: after the
    iterations for the counters `tx*nz, …, j-1`. -/
private def stAt (env : BufEnv) (cx cnx cny : U32) (m : Memory) (j : Nat) : Carry.State :=
  iter (fun k => Carry.body (buf env m «c») (BitVec.ofNat 32 k))
    (cx.toNat * (cnx.toNat + cny.toNat)) (j - cx.toNat * (cnx.toNat + cny.toNat))
    ⟨cx * (cnx + cny - 1) * 3, 0, buf env m «z»⟩

private theorem stAt_zero (env : BufEnv) (cx cnx cny : U32) (m : Memory) :
    stAt env cx cnx cny m (cx.toNat * (cnx.toNat + cny.toNat)) =
      ⟨cx * (cnx + cny - 1) * 3, 0, buf env m «z»⟩ := by
  unfold stAt
  rw [Nat.sub_self]
  rfl

private theorem stAt_succ (env : BufEnv) (cx cnx cny : U32) (m : Memory) {j : Nat}
    (h : cx.toNat * (cnx.toNat + cny.toNat) ≤ j) :
    stAt env cx cnx cny m (j + 1) =
      Carry.body (buf env m «c») (BitVec.ofNat 32 j) (stAt env cx cnx cny m j) := by
  unfold stAt
  rw [show j + 1 - cx.toNat * (cnx.toNat + cny.toNat) =
    (j - cx.toNat * (cnx.toNat + cny.toNat)) + 1 by omega, iter_succ, Nat.add_sub_cancel' h]

/-! ### Index facts of a working thread -/

section
variable {env : BufEnv} {cx cy cnx cny cjobs : U32}

/-- `zi` and `ze` are exact, and the job's limbs are in-bounds cells of `z`
    with indices below `2^32`. -/
private theorem idx (ct : Contract env cnx cny cjobs) (htx : cx.toNat < cjobs.toNat) :
    (cx * (cnx + cny)).toNat = cx.toNat * (cnx.toNat + cny.toNat) ∧
    (cx * (cnx + cny) + (cnx + cny - 1)).toNat =
      cx.toNat * (cnx.toNat + cny.toNat) + (cnx.toNat + cny.toNat - 1) ∧
    cx.toNat * (cnx.toNat + cny.toNat) + (cnx.toNat + cny.toNat) ≤ env.len «z» ∧
    cx.toNat * (cnx.toNat + cny.toNat) + (cnx.toNat + cny.toNat) ≤ 2^32 := by
  obtain ⟨_, hc, hz⟩ := Carry.contract cx cnx cny cjobs _ _ ct.lenc ct.bc ct.lenz htx
  obtain ⟨ezi, eze, _⟩ := Carry.in_bounds cx cnx cny cjobs (fun _ => 0) (fun _ => 0) _ _
    ct.pos ct.lenc ct.bc ct.lenz htx
  exact ⟨ezi, eze, hz, (Carry.limbs_fit _ _ cx.isLt ct.pos hc).1⟩

/-- After the last iteration the model's state is `Carry.final`. -/
private theorem stAt_final (ct : Contract env cnx cny cjobs) (htx : cx.toNat < cjobs.toNat)
    (m : Memory) :
    stAt env cx cnx cny m
        (cx.toNat * (cnx.toNat + cny.toNat) + (cnx.toNat + cny.toNat - 1)) =
      Carry.final cx (buf env m «z») (buf env m «c») cnx cny := by
  obtain ⟨ezi, eze, _⟩ := idx ct htx
  unfold stAt Carry.final
  rw [loop_eq_iter, eze, ezi, Nat.add_sub_cancel_left]

/-- The cells of `Writes` are in-bounds cells of `z` with exact indices. -/
private theorem zcell (ct : Contract env cnx cny cjobs) (htx : cx.toNat < cjobs.toNat) {n : Nat}
    (hn : n < cnx.toNat + cny.toNat) :
    (BitVec.ofNat 32 (cx.toNat * (cnx.toNat + cny.toNat) + n)).toNat =
      cx.toNat * (cnx.toNat + cny.toNat) + n ∧
    cx.toNat * (cnx.toNat + cny.toNat) + n < env.len «z» := by
  obtain ⟨_, _, hz, hb⟩ := idx ct htx
  exact ⟨toNat_ofNat_lt (by omega), by omega⟩

private theorem wcell (ct : Contract env cnx cny cjobs) {a : Addr}
    (h : Writes env cx cy cnx cny cjobs a) :
    ∃ k : U32, k.toNat < env.len «z» ∧ a = env.addr «z» k := by
  obtain ⟨act, n, hn, h⟩ := h
  obtain ⟨e, lt⟩ := zcell ct act.2 hn
  exact ⟨_, by rw [e]; exact lt, h⟩

/-- The cells of `Reads` are in-bounds cells of `c`. -/
private theorem rcell (ct : Contract env cnx cny cjobs) {a : Addr}
    (h : Reads env cx cy cnx cny cjobs a) :
    ∃ k : U32, k.toNat < env.len «c» ∧ a = env.addr «c» k := by
  obtain ⟨act, k, r, hk, hr, h⟩ := h
  obtain ⟨hc, hc', _⟩ := Carry.contract cx cnx cny cjobs _ _ ct.lenc ct.bc ct.lenz act.2
  exact ⟨_, by rw [toNat_ofNat_lt (by omega)]; omega, h⟩

/-- A thread's stores leave the cells of `c` as they were. -/
private theorem frame_c (ct : Contract env cnx cny cjobs) {m m' : Memory} {f : Buf}
    (fr : Result env «z» (Writes env cx cy cnx cny cjobs) m f m') (k : U32)
    (hk : k.toNat < env.len «c») : m' (env.addr «c» k) = m (env.addr «c» k) :=
  fr.frame _ (fun hw => by
    obtain ⟨k', hk', e⟩ := wcell ct hw
    exact ct.apart k' k hk' hk e.symm)

/-- Iteration `j` of the loop: the three loads and the store are in bounds
    and inside the footprints. -/
private theorem accesses (ct : Contract env cnx cny cjobs) (act : Active cx cy cjobs)
    (m : Memory) {j : Nat} (h1 : cx.toNat * (cnx.toNat + cny.toNat) ≤ j)
    (h2 : j < cx.toNat * (cnx.toNat + cny.toNat) + (cnx.toNat + cny.toNat - 1)) :
    ((stAt env cx cnx cny m j).ci.toNat < env.len «c» ∧
      Reads env cx cy cnx cny cjobs (env.addr «c» (stAt env cx cnx cny m j).ci)) ∧
    (((stAt env cx cnx cny m j).ci + 1).toNat < env.len «c» ∧
      Reads env cx cy cnx cny cjobs (env.addr «c» ((stAt env cx cnx cny m j).ci + 1))) ∧
    (((stAt env cx cnx cny m j).ci + 1 + 1).toNat < env.len «c» ∧
      Reads env cx cy cnx cny cjobs (env.addr «c» ((stAt env cx cnx cny m j).ci + 1 + 1))) ∧
    (BitVec.ofNat 32 j : U32).toNat < env.len «z» ∧
    Writes env cx cy cnx cny cjobs (env.addr «z» (BitVec.ofNat 32 j)) := by
  obtain ⟨_, _, _, hb⟩ := Carry.in_bounds cx cnx cny cjobs (buf env m «z») (buf env m «c») _ _
    ct.pos ct.lenc ct.bc ct.lenz act.2
  have hk : j - cx.toNat * (cnx.toNat + cny.toNat) < cnx.toNat + cny.toNat - 1 := by omega
  obtain ⟨_, _, hs⟩ := hb _ hk
  obtain ⟨e0, e1, e2, lt⟩ := hs (stAt env cx cnx cny m j) rfl
  obtain ⟨ez, ltz⟩ := zcell ct act.2 (show j - cx.toNat * (cnx.toNat + cny.toNat) <
    cnx.toNat + cny.toNat by omega)
  rw [Nat.add_sub_cancel' h1] at ez ltz
  exact ⟨⟨by omega, act, _, 0, hk, by omega, by rw [eq_ofNat e0, Nat.add_zero]⟩,
    ⟨by omega, act, _, 1, hk, by omega, by rw [eq_ofNat e1]⟩,
    ⟨by omega, act, _, 2, hk, by omega, by rw [eq_ofNat e2]⟩,
    by omega, act, j - cx.toNat * (cnx.toNat + cny.toNat), by omega,
    by rw [Nat.add_sub_cancel' h1]⟩

end

/-! ### The body -/

/-- `kexec` with the variable names of this kernel. -/
local syntax "cexec" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| cexec [$ls,*]) => `(tactic| kexec [«tx», «ty», «nx», «ny», «jobs», «nz», «nc»,
      «ci», «zi», «ze», «w», «i», «s0», «s1», «s2», «t», «cr», «z», «c», $ls,*])

/-- Loop invariant at the test with counter `j`: `ci`, `cr` and the cells
    of `z` are the model's loop state, and nothing outside `Writes` has
    changed. -/
private def Inv (env : BufEnv) (cx cy cnx cny cjobs : U32) (m : Memory) (j : Nat)
    (σ : State) : Prop :=
  σ.v32 «ze» = cx * (cnx + cny) + (cnx + cny - 1) ∧
  σ.v32 «ci» = (stAt env cx cnx cny m j).ci ∧
  σ.v64 «cr» = (stAt env cx cnx cny m j).cr ∧
  Result env «z» (Writes env cx cy cnx cny cjobs) m (stAt env cx cnx cny m j).z σ.mem ∧
  (σ.v32 «i»).toNat = j ∧
  cx.toNat * (cnx.toNat + cny.toNat) ≤ j ∧
  j ≤ cx.toNat * (cnx.toNat + cny.toNat) + (cnx.toNat + cny.toNat - 1)

/-- **Source level.** Under the contract, the body of `Carry` run as thread
    `(cx, cy)` from memory `m` terminates without a bounds fault, loads only
    `Reads` and stores only `Writes`, and leaves a memory whose buffer `z`
    is the model's `Carry.thread` on the buffers `z` and `c` of `m`, with
    every cell outside `Writes` unchanged. -/
theorem body_triple (env : BufEnv) (cx cy cnx cny cjobs : U32) (m : Memory)
    (ct : Contract env cnx cny cjobs) :
    Triple env (Reads env cx cy cnx cny cjobs) (Writes env cx cy cnx cny cjobs)
      (Entry cx cy cnx cny cjobs m) body
      (fun σ => Result env «z» (Writes env cx cy cnx cny cjobs) m
        (Carry.thread cx cy (buf env m «z») (buf env m «c») cnx cny cjobs) σ.mem) := by
  refine Triple.of_wp fun σ ⟨h0, h1, h2, h3, h4, hm⟩ => ?_
  unfold body
  cexec [h0, h1, h2, h3, h4, hm]
  simp only [Wp.ifThen_iff]
  cexec [h0, h1, h2, h3, h4, hm]
  refine ⟨fun hty => ⟨fun htx => ?_, fun htx => ?_⟩, fun hty => ?_⟩
  · -- a working thread
    have act : Active cx cy cjobs := ⟨hty, htx⟩
    obtain ⟨ezi, eze, hlz, hb⟩ := idx ct htx
    have hpos := ct.pos
    refine Wp.count (Inv env cx cy cnx cny cjobs m)
      (cx.toNat * (cnx.toNat + cny.toNat) + (cnx.toNat + cny.toNat - 1)) ?_ ?_ ?_ ?_
    · -- the invariant holds at the first test
      cexec [h0, h1, h2, h3, h4, hm, Inv]
      rw [ezi, stAt_zero]
      exact ⟨rfl, rfl, Result.init env «z» _ m, Nat.le_refl _, Nat.le_add_right _ _⟩
    · -- the counter and the bound
      intro j σ ⟨fze, _, _, _, fi, _⟩
      exact ⟨fi, by rw [Opd.eval_var32, fze, eze]⟩
    · -- one iteration
      intro j hj σ ⟨fze, fci, fcr, fr, fi, hlo, hhi⟩
      have fi' := eq_ofNat fi
      obtain ⟨⟨b0, r0⟩, ⟨b1, r1⟩, ⟨b2, r2⟩, bz, wz⟩ := accesses ct act m hlo hj
      have l0 := frame_c ct fr _ b0
      have l1 := frame_c ct fr _ b1
      have l2 := frame_c ct fr _ b2
      cexec [fze, fci, fcr, fi', l0, l1, l2, Inv]
      have hi1 : (BitVec.ofNat 32 j + 1 : U32).toNat = j + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
        omega
      rw [stAt_succ _ _ _ _ _ hlo]
      simp only [Carry.body, buf_toNat, true_and]
      exact ⟨b0, r0, b1, r1, b2, r2, bz, wz, fr.store ct.valid (by decide) bz wz _,
        hi1, by omega, by omega⟩
    · -- after the loop
      intro j σ ⟨fze, fci, fcr, fr, fi, hlo, hhi⟩ hn
      obtain rfl : j = cx.toNat * (cnx.toNat + cny.toNat) + (cnx.toNat + cny.toNat - 1) := by
        omega
      rw [stAt_final ct htx] at fci fcr fr
      cexec [fze, fci, fcr]
      have hk : (cx * (cnx + cny) + (cnx + cny - 1)).toNat < env.len «z» := by omega
      have hw : Writes env cx cy cnx cny cjobs
          (env.addr «z» (cx * (cnx + cny) + (cnx + cny - 1))) :=
        ⟨act, cnx.toNat + cny.toNat - 1, by omega, by rw [eq_ofNat eze]⟩
      rw [Carry.thread_active _ _ _ _ _ _ _ act.1 act.2]
      exact ⟨hk, hw, fr.store ct.valid (by decide) hk hw _⟩
  · -- `tx` is not a job
    rw [Carry.thread_idle _ _ _ _ _ _ _ (fun h => htx h.2)]
    exact Result.init env «z» _ m
  · -- `ty` is not row 0
    rw [Carry.thread_idle _ _ _ _ _ _ _ (fun h => hty h.1)]
    exact Result.init env «z» _ m

/-! ### What the result memory holds -/

section
variable {env : BufEnv} {tx ty nx ny jobs : U32}

/-- In the memory `m'` that a working thread leaves from `m`: if for every
    column `k < nc` the three cells `c[3*(tx*nc+k) ..+3]` of `m` decode to
    column `k` of the product of operands `tx` of two buffers `x` and `y`,
    then the `nx+ny` cells `z[tx*nz ..+nz]` decode to the product of the
    two operands, exactly (`Arith.Mul.Summary.carry_product`). -/
theorem product_of_result (ct : Contract env nx ny jobs) (act : Active tx ty jobs)
    {m m' : Memory}
    (h : Result env «z» (Writes env tx ty nx ny jobs) m
      (Carry.thread tx ty (buf env m «z») (buf env m «c») nx ny jobs) m')
    (x y : Buf)
    (hcols : ∀ k, k < nx.toNat + ny.toNat - 1 →
      decode (cells (buf env m «c») (3 * (tx.toNat * (nx.toNat + ny.toNat - 1) + k)) 3) =
        colSum (job x tx.toNat nx.toNat) (job y tx.toNat ny.toNat) nx.toNat ny.toNat k) :
    decode (cells (buf env m' «z») (tx.toNat * (nx.toNat + ny.toNat)) (nx.toNat + ny.toNat)) =
      value (job x tx.toNat nx.toNat) nx.toNat * value (job y tx.toNat ny.toNat) ny.toNat := by
  have cell : ∀ n, n < nx.toNat + ny.toNat →
      buf env m' «z» (tx.toNat * (nx.toNat + ny.toNat) + n) =
      Carry.thread tx ty (buf env m «z») (buf env m «c») nx ny jobs
        (tx.toNat * (nx.toNat + ny.toNat) + n) := by
    intro n hn
    obtain ⟨e, lt⟩ := zcell ct act.2 hn
    have := h.cells (BitVec.ofNat 32 _) (by rw [e]; exact lt)
    rwa [e] at this
  obtain ⟨_, hc, _⟩ := Carry.contract tx nx ny jobs _ _ ct.lenc ct.bc ct.lenz act.2
  have hcol : ∀ k, k < nx.toNat + ny.toNat - 1 →
      Carry.column (buf env m «c») (3 * (tx.toNat * (nx.toNat + ny.toNat - 1))) k =
        colSum (job x tx.toNat nx.toNat) (job y tx.toNat ny.toNat) nx.toNat ny.toNat k := by
    intro k hk
    have := hcols k hk
    rw [decode_cells3] at this
    unfold Carry.column Carry.col
    rw [← Nat.mul_add]
    exact this
  obtain ⟨_, hv, _⟩ := Summary.carry_product tx ty (buf env m «z») (buf env m «c») x y nx ny jobs
    act.1 act.2 ct.pos hc hcol
  rw [cells_congr cell]
  exact hv

/-- **Source level, value.** A working thread on the columns of a product
    leaves the limbs of the product in its `nx+ny` cells of `z` and changes
    nothing outside `Writes`. -/
theorem body_product (env : BufEnv) (cx cy cnx cny cjobs : U32) (m : Memory)
    (ct : Contract env cnx cny cjobs) (act : Active cx cy cjobs) (x y : Buf)
    (hcols : ∀ k, k < cnx.toNat + cny.toNat - 1 →
      decode (cells (buf env m «c») (3 * (cx.toNat * (cnx.toNat + cny.toNat - 1) + k)) 3) =
        colSum (job x cx.toNat cnx.toNat) (job y cx.toNat cny.toNat) cnx.toNat cny.toNat k) :
    Triple env (Reads env cx cy cnx cny cjobs) (Writes env cx cy cnx cny cjobs)
      (Entry cx cy cnx cny cjobs m) body
      (fun σ =>
        decode (cells (buf env σ.mem «z») (cx.toNat * (cnx.toNat + cny.toNat))
            (cnx.toNat + cny.toNat)) =
          value (job x cx.toNat cnx.toNat) cnx.toNat * value (job y cx.toNat cny.toNat) cny.toNat ∧
        ∀ a, ¬ Writes env cx cy cnx cny cjobs a → σ.mem a = m a) :=
  (body_triple env cx cy cnx cny cjobs m ct).post
    (fun _ h => ⟨product_of_result ct act h x y hcols, h.frame⟩)

/-- **Source level, idle.** A thread without work (`ty ≠ 0` or `tx ≥ jobs`)
    loads nothing, stores nothing and leaves the memory as it was. -/
theorem body_idle (env : BufEnv) (cx cy cnx cny cjobs : U32) (m : Memory)
    (ct : Contract env cnx cny cjobs) (idle : ¬ Active cx cy cjobs) :
    Triple env (fun _ => False) (fun _ => False) (Entry cx cy cnx cny cjobs m) body
      (fun σ => σ.mem = m) :=
  ((body_triple env cx cy cnx cny cjobs m ct).mono (fun _ h => idle h.1)
    (fun _ h => idle h.1)).post (fun _ h => funext fun a => h.frame a (fun hw => idle hw.1))

end

/-! ### The launch -/

/-- Every thread is passed the scalars `nx`, `ny`, `jobs` (parameters 2, 3
    and 4, after the two buffers). -/
structure Params (cfg : Nat → Config) (N : Nat) (nx ny jobs : U32) : Prop where
  nx : ∀ i, i < N → (cfg i).param32 2 = nx
  ny : ∀ i, i < N → (cfg i).param32 3 = ny
  jobs : ∀ i, i < N → (cfg i).param32 4 = jobs

/-- The launch covers the work: every job has a thread in row 0. -/
def Covers (cfg : Nat → Config) (N : Nat) (jobs : U32) : Prop :=
  ∀ j, j < jobs.toNat → ∃ i, i < N ∧ (cfg i).ty = 0 ∧ (cfg i).tx.toNat = j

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
    (Carry.thread (cfg i).tx (cfg i).ty (buf env m «z») (buf env m «c») nx ny jobs) m'

/-- Each thread alone, from the entry state of the launch: `body_triple`. -/
private theorem alone (ct : Contract env nx ny jobs) (p : Params cfg N nx ny jobs) (i : Nat)
    (hi : i < N) :
    kernel.Alone env cfg L₀ (R env cfg nx ny jobs) (W env cfg nx ny jobs)
      (Q env cfg nx ny jobs L₀.mem) i :=
  Kernel.Alone.of_triple (R := R env cfg nx ny jobs) (W := W env cfg nx ny jobs)
    (Q := Q env cfg nx ny jobs L₀.mem)
    (body_triple env (cfg i).tx (cfg i).ty nx ny jobs L₀.mem ct)
    ⟨rfl, rfl, p.nx i hi, p.ny i hi, p.jobs i hi, rfl⟩

/-- No thread stores a cell that another thread loads or stores: `z` is
    apart from `c`, and different working threads own different limbs. -/
private theorem disjoint (ct : Contract env nx ny jobs) (d : Distinct cfg N) :
    Disjoint N (R env cfg nx ny jobs) (W env cfg nx ny jobs) := by
  intro i j hi hj hij a ⟨acti, n, hn, ha⟩
  obtain ⟨e, lt⟩ := zcell ct acti.2 hn
  refine ⟨fun hread => ?_, fun ⟨actj, n', hn', ha'⟩ => ?_⟩
  · obtain ⟨k, hk, hc⟩ := rcell ct hread
    exact ct.apart _ k (by rw [e]; exact lt) hk (ha.symm.trans hc)
  · obtain ⟨e', lt'⟩ := zcell ct actj.2 hn'
    have h := congrArg BitVec.toNat (env.addr_inj ct.valid (b := «z») (by decide)
      (by rw [e]; exact lt) (by rw [e']; exact lt') (ha.symm.trans ha'))
    rw [e, e'] at h
    obtain ⟨hx, _⟩ := Carry.limbs_disjoint hn hn' h
    exact d i j hi hj hij ⟨BitVec.eq_of_toNat_eq hx, acti.1.trans actj.1.symm⟩

/-- **Launch level.** Take a launch of the generated PTX of `Carry` under
    the contract, with threads of pairwise different coordinates. After
    every complete interleaving, for every working thread (`ty = 0`,
    `tx < jobs`): if the column cells of job `tx` in the initial memory
    decode to the columns of the product of operands `tx` of two buffers
    `x`, `y`, then the `nx+ny` cells `z[tx*nz ..+nz]` decode to the product
    of the two operands. No cell outside the threads' `Writes` has changed. -/
theorem launch (ready : kernel.Ready env cfg N L₀) (ct : Contract env nx ny jobs)
    (p : Params cfg N nx ny jobs) (d : Distinct cfg N) {steps : Nat} {L : Launch Thread}
    (h : LSteps (kernel.threads cfg) N steps L₀ L)
    (done : ∀ i, i < N → (L.thr i).halted = true) :
    (∀ i, i < N → Active (cfg i).tx (cfg i).ty jobs → ∀ x y : Buf,
      (∀ k, k < nx.toNat + ny.toNat - 1 →
        decode (cells (buf env L₀.mem «c»)
            (3 * ((cfg i).tx.toNat * (nx.toNat + ny.toNat - 1) + k)) 3) =
          colSum (job x (cfg i).tx.toNat nx.toNat) (job y (cfg i).tx.toNat ny.toNat)
            nx.toNat ny.toNat k) →
      decode (cells (buf env L.mem «z») ((cfg i).tx.toNat * (nx.toNat + ny.toNat))
          (nx.toNat + ny.toNat)) =
        value (job x (cfg i).tx.toNat nx.toNat) nx.toNat *
          value (job y (cfg i).tx.toNat ny.toNat) ny.toNat) ∧
    (∀ a, (∀ i, i < N → ¬ Writes env (cfg i).tx (cfg i).ty nx ny jobs a) → L.mem a = L₀.mem a) := by
  obtain ⟨_, hl⟩ := kernel.launch (by decide) ready (fun i hi => alone ct p i hi)
    (disjoint ct d)
  obtain ⟨hres, hframe⟩ := (hl h).2.2 done
  refine ⟨fun i hi act x y hcols => ?_, hframe⟩
  obtain ⟨m', hm', hagree⟩ := hres i hi
  rw [cells_congr (z' := buf env m' «z») (fun n hn => hagree _ (.inr ⟨act, n, hn, rfl⟩))]
  exact product_of_result ct act hm' x y hcols

/-- With a thread for every job, on columns that are the columns of the
    products, every product is computed. -/
theorem launch_products (ready : kernel.Ready env cfg N L₀) (ct : Contract env nx ny jobs)
    (p : Params cfg N nx ny jobs) (d : Distinct cfg N) (cov : Covers cfg N jobs) (x y : Buf)
    (hcols : ∀ j k, j < jobs.toNat → k < nx.toNat + ny.toNat - 1 →
      decode (cells (buf env L₀.mem «c») (3 * (j * (nx.toNat + ny.toNat - 1) + k)) 3) =
        colSum (job x j nx.toNat) (job y j ny.toNat) nx.toNat ny.toNat k)
    {steps : Nat} {L : Launch Thread} (h : LSteps (kernel.threads cfg) N steps L₀ L)
    (done : ∀ i, i < N → (L.thr i).halted = true) (j : Nat) (hj : j < jobs.toNat) :
    decode (cells (buf env L.mem «z») (j * (nx.toNat + ny.toNat)) (nx.toNat + ny.toNat)) =
      value (job x j nx.toNat) nx.toNat * value (job y j ny.toNat) ny.toNat := by
  obtain ⟨i, hi, hty, rfl⟩ := cov j hj
  exact (launch ready ct p d h done).1 i hi ⟨hty, hj⟩ x y (fun k hk => hcols _ k hj hk)

/-- Under the same hypotheses no interleaving gets stuck or runs forever:
    the number of steps is bounded, and every reachable state of the launch
    is complete or can take a step. -/
theorem launch_progress (ready : kernel.Ready env cfg N L₀) (ct : Contract env nx ny jobs)
    (p : Params cfg N nx ny jobs) (d : Distinct cfg N) :
    ∃ bound, ∀ {n : Nat} {L : Launch Thread}, LSteps (kernel.threads cfg) N n L₀ L →
      n ≤ bound ∧
      ((∀ i, i < N → (L.thr i).halted = true) ∨ ∃ L', LStep (kernel.threads cfg) N L L') := by
  obtain ⟨b, hl⟩ := kernel.launch (by decide) ready (fun i hi => alone ct p i hi)
    (disjoint ct d)
  exact ⟨b, fun h => ⟨(hl h).1, (hl h).2.1⟩⟩

/-- A complete interleaving exists, so `launch` is about something. -/
theorem launch_complete (ready : kernel.Ready env cfg N L₀) (ct : Contract env nx ny jobs)
    (p : Params cfg N nx ny jobs) (d : Distinct cfg N) :
    ∃ steps L, LSteps (kernel.threads cfg) N steps L₀ L ∧
      ∀ i, i < N → (L.thr i).halted = true := by
  obtain ⟨_, hl⟩ := launch_progress ready ct p d
  exact exists_complete (done := fun L : Launch Thread => ∀ i, i < N → (L.thr i).halted = true) hl

end

/-! ### The compiler's output -/

theorem mem_registry : kernel ∈ registry := by simp [registry]

/-- A successful compilation under the name `Carry` has this syntax tree's
    Go spelling as its source and the rendering of its lowering as its
    target, so the theorems above are about the compiler's output. -/
theorem compiled {source target : ByteArray}
    (h : compileKern "Carry" source = some target) :
    source = canonicalGo kernel ∧ target = canonicalPtx kernel := by
  obtain ⟨k, hk, hname, -, hs, ht, -⟩ := compileKern_sound h
  have e := lookup_complete hk
  rw [hname, show lookup "Carry" = some kernel from lookup_complete mem_registry] at e
  cases e
  exact ⟨hs, ht⟩

/-- **Endpoint.** `launch` for the bytes of the compiler: a source accepted
    under the name `Carry` is the Go spelling of a kernel `k`, the target is
    the PTX rendering of its lowering, and every complete interleaving of a
    launch of that lowering resolves columns of products into products. -/
theorem compiled_launch {source target : ByteArray}
    (hc : compileKern "Carry" source = some target) :
    ∃ k : Kernel, source = canonicalGo k ∧ target = canonicalPtx k ∧
      ∀ {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread} {nx ny jobs : U32},
        k.Ready env cfg N L₀ → Contract env nx ny jobs → Params cfg N nx ny jobs →
        Distinct cfg N →
        ∀ {steps : Nat} {L : Launch Thread}, LSteps (k.threads cfg) N steps L₀ L →
        (∀ i, i < N → (L.thr i).halted = true) →
        (∀ i, i < N → Active (cfg i).tx (cfg i).ty jobs → ∀ x y : Buf,
          (∀ k, k < nx.toNat + ny.toNat - 1 →
            decode (cells (buf env L₀.mem «c»)
                (3 * ((cfg i).tx.toNat * (nx.toNat + ny.toNat - 1) + k)) 3) =
              colSum (job x (cfg i).tx.toNat nx.toNat) (job y (cfg i).tx.toNat ny.toNat)
                nx.toNat ny.toNat k) →
          decode (cells (buf env L.mem «z») ((cfg i).tx.toNat * (nx.toNat + ny.toNat))
              (nx.toNat + ny.toNat)) =
            value (job x (cfg i).tx.toNat nx.toNat) nx.toNat *
              value (job y (cfg i).tx.toNat ny.toNat) ny.toNat) ∧
        (∀ a, (∀ i, i < N → ¬ Writes env (cfg i).tx (cfg i).ty nx ny jobs a) →
          L.mem a = L₀.mem a) :=
  ⟨kernel, (compiled hc).1, (compiled hc).2,
    fun ready ct p d _ _ h done => launch ready ct p d h done⟩

end Kern.Carry
