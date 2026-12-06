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
    (h : Writes env cx cy cnx cny cjobs a) : ∃ k : U32, k.toNat < env.len «z» ∧ a = env.addr «z» k := by
  obtain ⟨act, n, hn, h⟩ := h
  obtain ⟨e, lt⟩ := zcell ct act.2 hn
  exact ⟨_, by rw [e]; exact lt, h⟩

/-- The cells of `Reads` are in-bounds cells of `c`. -/
private theorem rcell (ct : Contract env cnx cny cjobs) {a : Addr}
    (h : Reads env cx cy cnx cny cjobs a) : ∃ k : U32, k.toNat < env.len «c» ∧ a = env.addr «c» k := by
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
      have hw : Writes env cx cy cnx cny cjobs (env.addr «z» (cx * (cnx + cny) + (cnx + cny - 1))) :=
        ⟨act, cnx.toNat + cny.toNat - 1, by omega, by rw [eq_ofNat eze]⟩
      rw [Carry.thread_active _ _ _ _ _ _ _ act.1 act.2]
      exact ⟨hk, hw, fr.store ct.valid (by decide) hk hw _⟩
  · -- `tx` is not a job
    rw [Carry.thread_idle _ _ _ _ _ _ _ (fun h => htx h.2)]
    exact Result.init env «z» _ m
  · -- `ty` is not row 0
    rw [Carry.thread_idle _ _ _ _ _ _ _ (fun h => hty h.1)]
    exact Result.init env «z» _ m

end Kern.Carry
