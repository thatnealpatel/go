import Proofs.Kern.Kernels.MontExpBody
import Proofs.Kern.Kernels.MontMulOutcome
import Proofs.Kern.Compile
import Proofs.Arith.Mont.Summary

/-! `MontExp` end to end: from the bytes the compiler accepts to the modular
powers a launch of its PTX leaves in memory.

    func MontExp(tx, ty uint32, z, c, s []uint32, n, e, jobs uint32)

1. `body_triple` (`MontExpBody.lean`): one thread of the Go-subset body
   computes exactly `Arith.Mont.montExp`, with the kernel's own multiply
   step, on the limbs of its record, inside its footprint, without a
   bounds fault.
2. `launch_exact`: under the launch contract (`Contract`), every
   interleaving of the PTX threads of the lowered kernel terminates, and
   every complete one leaves each working thread's output slot equal to
   `montExp` of its record and changes nothing outside the output slots
   and scratch regions.
3. `launch`: if every record meets its arithmetic contract (`Record`), that
   slot is `x^y mod m` (`Arith.Mont.Summary.montexp_endpoint`).
4. `compiled`, `compiled_launch`: the kernel is the one the byte compiler
   compiles under the name `"MontExp"`, and the threads of the launch run
   the code whose rendering is the compiler's output. -/
namespace Kern.MontExp
open Ptx Kern.Mont Ast.MontExp
open Arith.Mont (Limbs val montExp)

/-- Job `t` of a launch that starts from memory `mem`. -/
def job (env : BufEnv) (mem : Memory) (n e t : U32) : Job := ⟨env, mem, t, n, e⟩

/-! Record `t` of `c` in memory `μ`, at `c[t*(3n+e+1):]`: the modulus, the
constant `R² mod m`, the base, the exponent and `mp`; and output slot `t`
of `z`. -/

def modulus (env : BufEnv) (μ : Memory) (n e t : U32) : Limbs :=
  limbs env μ «c» (t * (n * 3 + e + 1))
def rsquare (env : BufEnv) (μ : Memory) (n e t : U32) : Limbs :=
  limbs env μ «c» (t * (n * 3 + e + 1) + n)
def base (env : BufEnv) (μ : Memory) (n e t : U32) : Limbs :=
  limbs env μ «c» (t * (n * 3 + e + 1) + n + n)
def exponent (env : BufEnv) (μ : Memory) (n e t : U32) : Limbs :=
  limbs env μ «c» (t * (n * 3 + e + 1) + n + n + n)
def mpWord (env : BufEnv) (μ : Memory) (n e t : U32) : U32 :=
  μ (env.addr «c» (t * (n * 3 + e + 1) + n + n + n + e))
def output (env : BufEnv) (μ : Memory) (n t : U32) : Limbs := limbs env μ «z» (t * n)

/-- The launch contract of `MontExp`: layout only. -/
structure Contract (env : BufEnv) (n e jobs : U32) : Prop where
  /-- the three buffers are 4-aligned and do not wrap the address space -/
  valid : env.Valid 3
  /-- at least one limb -/
  n1 : 1 ≤ n.toNat
  /-- `c` has a record of `3n+e+1` words per job, `s` has `5n+1` words per
      job, `z` has `n` words per job -/
  lenC : jobs.toNat * (3 * n.toNat + e.toNat + 1) ≤ env.len «c»
  lenS : jobs.toNat * (5 * n.toNat + 1) ≤ env.len «s»
  lenZ : jobs.toNat * n.toNat ≤ env.len «z»
  /-- the u32 indices do not wrap -/
  c32 : env.len «c» < 2^32
  s32 : env.len «s» < 2^32
  z32 : env.len «z» ≤ 2^32
  /-- the operation count `64e+3` is a u32 -/
  ops32 : 64 * e.toNat + 3 < 2^32
  /-- the buffers do not overlap -/
  apartCS : Apart env «c» «s»
  apartCZ : Apart env «c» «z»
  apartSZ : Apart env «s» «z»

section
variable {env : BufEnv} {mem : Memory} {n e jobs : U32}

/-- The launch contract gives every job its thread contract. -/
theorem Contract.ok (ct : Contract env n e jobs) {t : U32} (ht : t.toNat < jobs.toNat) :
    (job env mem n e t).Ok where
  valid := ct.valid
  n1 := ct.n1
  lenC := Nat.le_trans (Nat.mul_le_mul_right _ ht) ct.lenC
  lenS := Nat.le_trans (Nat.mul_le_mul_right _ ht) ct.lenS
  lenZ := Nat.le_trans (Nat.mul_le_mul_right _ ht) ct.lenZ
  c32 := ct.c32
  s32 := ct.s32
  z32 := ct.z32
  ops32 := ct.ops32
  apartCS := ct.apartCS
  apartCZ := ct.apartCZ
  apartSZ := ct.apartSZ

/-- No job stores a cell of `c`. -/
theorem Contract.wr_not_c (ct : Contract env n e jobs) {t : U32} (ht : t.toNat < jobs.toNat)
    {x : Addr} (hx : (job env mem n e t).Wr x) {i : U32} (hi : i.toNat < env.len «c») :
    x ≠ env.addr «c» i := by
  have okt : (job env mem n e t).Ok := ct.ok ht
  rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact okt.spanS.apart ct.apartCS.symm hj hi
  · exact okt.spanZ.apart ct.apartCZ.symm hj hi

/-- A job stores no cell that a different job loads or stores. -/
theorem Contract.wr_disjoint (ct : Contract env n e jobs) {t u : U32}
    (ht : t.toNat < jobs.toNat) (hu : u.toNat < jobs.toNat) (hne : t ≠ u) {x : Addr}
    (hx : (job env mem n e t).Wr x) :
    ¬ (job env mem n e u).Rd x ∧ ¬ (job env mem n e u).Wr x := by
  have okt : (job env mem n e t).Ok := ct.ok ht
  have oku : (job env mem n e u).Ok := ct.ok hu
  have scr : ∀ j k, j < (job env mem n e t).SL → k < (job env mem n e u).SL →
      env.addr «s» ((job env mem n e t).sx + BitVec.ofNat 32 j) ≠
        env.addr «s» ((job env mem n e u).sx + BitVec.ofNat 32 k) := by
    intro j k hj hk
    refine okt.spanS.ne ct.valid (by decide) oku.spanS hj hk ?_
    rw [okt.sx_toNat, oku.sx_toNat]
    exact slot_ne (fun e => hne (BitVec.eq_of_toNat_eq e)) hj hk
  refine ⟨fun hr => ?_, fun hw => ?_⟩
  · rcases hr with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
    · exact ct.wr_not_c ht hx (oku.spanC.inb hk) e
    · rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact scr j k hj hk e
      · exact oku.spanS.apart ct.apartSZ hk (okt.spanZ.inb hj) e.symm
  · rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rcases hw with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
      · exact scr j k hj hk e
      · exact okt.spanS.apart ct.apartSZ hj (oku.spanZ.inb hk) e
    · rcases hw with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
      · exact oku.spanS.apart ct.apartSZ hk (okt.spanZ.inb hj) e.symm
      · refine okt.spanZ.ne ct.valid (by decide) oku.spanZ hj hk ?_ e
        rw [okt.oz_toNat, oku.oz_toNat]
        exact slot_ne (fun e => hne (BitVec.eq_of_toNat_eq e)) hj hk

end

/-- The compiler's kernel refers only to its declared variables and buffers. -/
theorem wf : kernel.wf = true := by decide

/-- **Launch level, exact.** Let `N` threads with pairwise different
    `(tx, ty)` start at the entry of the lowered `MontExp` with the buffer
    bases of `env` and the scalar parameters `n`, `e`, `jobs`, under the
    launch contract. Then every interleaving of PTX steps terminates
    (`Outcome`), and in every complete one

    * for each thread with `ty = 0` and `tx < jobs`, output slot `tx` of
      `z` holds, limb for limb, the result of `montExp` with the kernel's
      multiply step on the initial contents of record `tx`, of the thread's
      scratch and of the output slot;
    * every cell outside the scratch regions and output slots of the jobs
      is unchanged, in particular
    * every cell of `c`. -/
theorem launch_exact {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread}
    (ready : kernel.Ready env cfg N L₀) {n e jobs : U32}
    (params : ∀ i, i < N →
      (cfg i).param32 3 = n ∧ (cfg i).param32 4 = e ∧ (cfg i).param32 5 = jobs)
    (contract : Contract env n e jobs)
    (distinct : ∀ i j, i < N → j < N → i ≠ j →
      ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty)) :
    Outcome (kernel.threads cfg) N L₀ (fun L =>
      (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < jobs.toNat →
        ∀ k, k < n.toNat →
          output env L.mem n (cfg i).tx k =
            montExp (job env L₀.mem n e (cfg i).tx).mm (base env L₀.mem n e (cfg i).tx)
              (rsquare env L₀.mem n e (cfg i).tx) (exponent env L₀.mem n e (cfg i).tx) n.toNat e
              (job env L₀.mem n e (cfg i).tx).sl0 (output env L₀.mem n (cfg i).tx) k) ∧
      (∀ x, (∀ t : U32, t.toNat < jobs.toNat → ¬ (job env L₀.mem n e t).Wr x) →
        L.mem x = L₀.mem x) ∧
      (∀ i : U32, i.toNat < env.len «c» → L.mem (env.addr «c» i) = L₀.mem (env.addr «c» i))) := by
  have alone : ∀ i, i < N → kernel.Alone env cfg L₀
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < jobs.toNat) ∧
        (job env L₀.mem n e (cfg i).tx).Rd x)
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < jobs.toNat) ∧
        (job env L₀.mem n e (cfg i).tx).Wr x)
      (fun i μ =>
        ((cfg i).ty = 0 → (cfg i).tx.toNat < jobs.toNat →
          ∃ G T, (job env L₀.mem n e (cfg i).tx).Mem G T
            (montExp (job env L₀.mem n e (cfg i).tx).mm (job env L₀.mem n e (cfg i).tx).X
              (job env L₀.mem n e (cfg i).tx).RR (job env L₀.mem n e (cfg i).tx).Y
              (job env L₀.mem n e (cfg i).tx).N e (job env L₀.mem n e (cfg i).tx).sl0
              (job env L₀.mem n e (cfg i).tx).Z0) μ) ∧
        (¬ ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < jobs.toNat) → μ = L₀.mem)) i := by
    intro i hi
    obtain ⟨h3, h4, h5⟩ := params i hi
    exact Kernel.Alone.of_triple
      (body_triple (job env L₀.mem n e (cfg i).tx) (cfg i).ty jobs
        (fun _ hx => contract.ok hx)) ⟨rfl, rfl, h3, h4, h5, rfl⟩
  have disjoint : Disjoint N
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < jobs.toNat) ∧
        (job env L₀.mem n e (cfg i).tx).Rd x)
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < jobs.toNat) ∧
        (job env L₀.mem n e (cfg i).tx).Wr x) := by
    intro i j hi hj hij x ⟨⟨yi, xi⟩, hw⟩
    have hne : ∀ (_ : (cfg j).ty = 0), (cfg i).tx ≠ (cfg j).tx :=
      fun yj e => distinct i j hi hj hij ⟨e, yi.trans yj.symm⟩
    exact ⟨fun ⟨⟨yj, xj⟩, hr⟩ => (contract.wr_disjoint xi xj (hne yj) hw).1 hr,
      fun ⟨⟨yj, xj⟩, hw'⟩ => (contract.wr_disjoint xi xj (hne yj) hw).2 hw'⟩
  obtain ⟨bound, hl⟩ := kernel.launch wf ready alone disjoint
  refine ⟨bound, fun {steps L} h => ?_⟩
  obtain ⟨hb, hprog, hdone⟩ := hl h
  refine ⟨hb, hprog, fun done => ?_⟩
  obtain ⟨hres, hframe⟩ := hdone done
  have frame : ∀ x, (∀ t : U32, t.toNat < jobs.toNat → ¬ (job env L₀.mem n e t).Wr x) →
      L.mem x = L₀.mem x :=
    fun x hx => hframe x (fun i _ ⟨⟨_, xi⟩, hw⟩ => hx (cfg i).tx xi hw)
  refine ⟨fun i hi hy hx k hk => ?_, frame, fun i hi => ?_⟩
  · obtain ⟨μ, ⟨hq, -⟩, hagree⟩ := hres i hi
    obtain ⟨G, T, hmem⟩ := hq hy hx
    exact (hagree _ (.inr ⟨⟨hy, hx⟩, Job.wrZ (J := job env L₀.mem n e (cfg i).tx) hk⟩)).trans
      (hmem.out k hk)
  · exact frame _ (fun t ht hw => contract.wr_not_c ht hw hi rfl)

/-- The arithmetic contract of record `t` in memory `μ`: with `m` the
    modulus and `R = 2^(32n)`, `m·mp ≡ -1 (mod 2^32)` (so `m` is odd), the
    base is below `m`, and the record's constant is `R² mod m`. -/
structure Record (env : BufEnv) (μ : Memory) (n e t : U32) : Prop where
  inv : val (modulus env μ n e t) n.toNat * (mpWord env μ n e t).toNat % 2^32 = 2^32 - 1
  reduced : val (base env μ n e t) n.toNat < val (modulus env μ n e t) n.toNat
  rsq : val (rsquare env μ n e t) n.toNat =
    2^(32 * n.toNat) * 2^(32 * n.toNat) % val (modulus env μ n e t) n.toNat

/-- **MontExp, launch level.** Hypotheses: `N` threads with pairwise
    different `(tx, ty)` at the entry of the lowered kernel (`ready`), all
    passed the buffer bases of `env` and the scalars `n`, `e`, `jobs`
    (`params`); the launch contract (`contract`: valid non-overlapping
    buffers, lengths, u32 ranges, `n ≥ 1`, `64e+3 < 2^32`); and every
    record meets its arithmetic contract in the initial memory (`records`).

    Conclusion: every interleaving of the PTX threads terminates without
    getting stuck, and every complete one leaves, for each thread with
    `ty = 0` and `tx < jobs`, the number `x^y mod m` of record `tx` in
    output slot `tx`; no cell outside the jobs' scratch regions and output
    slots is changed, in particular no cell of `c`. -/
theorem launch {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread}
    (ready : kernel.Ready env cfg N L₀) {n e jobs : U32}
    (params : ∀ i, i < N →
      (cfg i).param32 3 = n ∧ (cfg i).param32 4 = e ∧ (cfg i).param32 5 = jobs)
    (contract : Contract env n e jobs)
    (distinct : ∀ i j, i < N → j < N → i ≠ j →
      ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty))
    (records : ∀ t : U32, t.toNat < jobs.toNat → Record env L₀.mem n e t) :
    Outcome (kernel.threads cfg) N L₀ (fun L =>
      (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < jobs.toNat →
        val (output env L.mem n (cfg i).tx) n.toNat =
          val (base env L₀.mem n e (cfg i).tx) n.toNat ^
            val (exponent env L₀.mem n e (cfg i).tx) e.toNat %
            val (modulus env L₀.mem n e (cfg i).tx) n.toNat) ∧
      (∀ x, (∀ t : U32, t.toNat < jobs.toNat → ¬ (job env L₀.mem n e t).Wr x) →
        L.mem x = L₀.mem x) ∧
      (∀ i : U32, i.toNat < env.len «c» → L.mem (env.addr «c» i) = L₀.mem (env.addr «c» i))) := by
  refine (launch_exact ready params contract distinct).mono ?_
  intro L ⟨hexact, hframe, hc⟩
  refine ⟨fun i hi hy hx => ?_, hframe, hc⟩
  have r := records _ hx
  rw [Arith.Mont.val_congr (hexact i hi hy hx)]
  exact Arith.Mont.Summary.montexp_endpoint (modulus env L₀.mem n e (cfg i).tx)
    (base env L₀.mem n e (cfg i).tx) (rsquare env L₀.mem n e (cfg i).tx)
    (exponent env L₀.mem n e (cfg i).tx) (mpWord env L₀.mem n e (cfg i).tx) n.toNat e
    (job env L₀.mem n e (cfg i).tx).sl0 (output env L₀.mem n (cfg i).tx) r.inv contract.ops32
    r.reduced r.rsq

/-! ### The compiler's kernel -/

/-- The kernel registered under the name `"MontExp"` is the syntax tree
    these theorems are about. -/
theorem lookup_eq : lookup "MontExp" = some kernel :=
  lookup_complete (k := kernel) (by simp [registry])

/-- The byte compiler asked for `"MontExp"` succeeds only on the Go
    spelling of `kernel`, and its output is the rendering of the lowering
    of `kernel`, the code that the threads of `launch` execute
    (`kernel.threads cfg i = Ptx.system (lowerKernel kernel) (cfg i)`). -/
theorem compiled {source target : ByteArray}
    (h : compileKern "MontExp" source = some target) :
    source = canonicalGo kernel ∧ target = canonicalPtx kernel := by
  obtain ⟨k, hk, hname, -, hs, ht, -⟩ := compileKern_sound h
  have e : some k = some kernel := by rw [← lookup_complete hk, hname, lookup_eq]
  injection e with e
  subst e
  exact ⟨hs, ht⟩

/-- **MontExp, end to end.** For every successful compilation of the
    name `"MontExp"`: the source is the Go spelling of a kernel `k`, the
    target is the rendering of `lowerKernel k`, and every launch of the
    threads `Ptx.system (lowerKernel k) (cfg i)` under the hypotheses of
    `launch` has the outcome of `launch`. -/
theorem compiled_launch {source target : ByteArray}
    (h : compileKern "MontExp" source = some target) :
    ∃ k : Kernel, source = k.go.toUTF8 ∧ target = k.ptx.toUTF8 ∧
      ∀ {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread} {n e jobs : U32},
        k.Ready env cfg N L₀ →
        (∀ i, i < N →
          (cfg i).param32 3 = n ∧ (cfg i).param32 4 = e ∧ (cfg i).param32 5 = jobs) →
        Contract env n e jobs →
        (∀ i j, i < N → j < N → i ≠ j →
          ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty)) →
        (∀ t : U32, t.toNat < jobs.toNat → Record env L₀.mem n e t) →
        Outcome (fun i => system (lowerKernel k) (cfg i)) N L₀ (fun L =>
          (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < jobs.toNat →
            val (output env L.mem n (cfg i).tx) n.toNat =
              val (base env L₀.mem n e (cfg i).tx) n.toNat ^
                val (exponent env L₀.mem n e (cfg i).tx) e.toNat %
                val (modulus env L₀.mem n e (cfg i).tx) n.toNat) ∧
          (∀ x, (∀ t : U32, t.toNat < jobs.toNat → ¬ (job env L₀.mem n e t).Wr x) →
            L.mem x = L₀.mem x) ∧
          (∀ i : U32, i.toNat < env.len «c» →
            L.mem (env.addr «c» i) = L₀.mem (env.addr «c» i))) :=
  ⟨kernel, (compiled h).1, (compiled h).2,
    fun ready params contract distinct records => launch ready params contract distinct records⟩

end Kern.MontExp
