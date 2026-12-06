import Proofs.Kern.Kernels.MontMulBody
import Proofs.Kern.Parallel
import Proofs.Kern.Compile
import Proofs.Arith.Mont.Summary

/-! `MontMul` end to end: from the bytes the compiler accepts to the
Montgomery products a launch of its PTX leaves in memory.

    func MontMul(tx, ty uint32, p, a, b, d, m, s []uint32, mp, n, jobs uint32)

1. `body_triple` (`MontMulBody.lean`): one thread of the Go-subset body
   computes exactly `Arith.Mont.montMulCore` on the limbs of its slots,
   inside its footprint, without a bounds fault.
2. `launch_exact`: under the launch contract (`Contract`), every
   interleaving of the PTX threads of the lowered kernel terminates, and
   every complete one leaves each working thread's destination slot equal
   to `montMulCore` of its source slots and changes nothing outside the
   destination slots and scratch regions.
3. `launch`: with `m·mp ≡ -1 (mod 2^32)` and the product bound, that slot
   is the Montgomery product (`Arith.Mont.Summary.montmul_endpoint`).
4. `compiled`, `compiled_launch`: the kernel is the one the byte compiler
   compiles under the name `"MontMul"`, and the threads of the launch run
   the code whose rendering is the compiler's output. -/
namespace Kern.MontMul
open Ptx Kern.Mont Ast.MontMul
open Arith.Mont (Limbs val montMulCore invPow2)

/-- Slot `k` of `p` in memory `μ`: the limbs `p[k*n], p[k*n+1], …`. -/
def slot (env : BufEnv) (μ : Memory) (n k : U32) : Limbs := limbs env μ «p» (k * n)

/-- The limbs of the modulus `m` in memory `μ`. -/
def modulus (env : BufEnv) (μ : Memory) : Limbs := limbs env μ «m» 0

/-- Job `t` of a launch that starts from memory `mem`. -/
def job (env : BufEnv) (mem : Memory) (mp n t : U32) : Job := ⟨env, mem, t, mp, n⟩

/-- The launch contract of `MontMul`, stated on the initial memory `mem`
    (from which the slot numbers `a[t]`, `b[t]`, `d[t]` are read). -/
structure Contract (env : BufEnv) (mem : Memory) (n jobs : U32) : Prop where
  /-- the six buffers are 4-aligned and do not wrap the address space -/
  valid : env.Valid 6
  /-- `a`, `b`, `d` have an entry per job and `m` has `n` limbs -/
  lenA : jobs.toNat ≤ env.len «a»
  lenB : jobs.toNat ≤ env.len «b»
  lenD : jobs.toNat ≤ env.len «d»
  lenM : n.toNat ≤ env.len «m»
  /-- the u32 indices into `p` do not wrap -/
  lenP : env.len «p» ≤ 2^32
  /-- `s` has `n+1` words per job, and the end of the last scratch region,
      `jobs*(n+1)`, is a u32 -/
  lenS : jobs.toNat * (n.toNat + 1) ≤ env.len «s»
  s32 : jobs.toNat * (n.toNat + 1) < 2^32
  /-- every slot number names a slot inside `p` -/
  slotA : ∀ t : U32, t.toNat < jobs.toNat →
    ((mem (env.addr «a» t)).toNat + 1) * n.toNat ≤ env.len «p»
  slotB : ∀ t : U32, t.toNat < jobs.toNat →
    ((mem (env.addr «b» t)).toNat + 1) * n.toNat ≤ env.len «p»
  slotD : ∀ t : U32, t.toNat < jobs.toNat →
    ((mem (env.addr «d» t)).toNat + 1) * n.toNat ≤ env.len «p»
  /-- `d` is injective -/
  injD : ∀ t u : U32, t.toNat < jobs.toNat → u.toNat < jobs.toNat →
    mem (env.addr «d» t) = mem (env.addr «d» u) → t = u
  /-- no destination is a source of any job -/
  neA : ∀ t u : U32, t.toNat < jobs.toNat → u.toNat < jobs.toNat →
    mem (env.addr «d» t) ≠ mem (env.addr «a» u)
  neB : ∀ t u : U32, t.toNat < jobs.toNat → u.toNat < jobs.toNat →
    mem (env.addr «d» t) ≠ mem (env.addr «b» u)
  /-- `p` and `s` overlap no other buffer (`a`, `b`, `d`, `m` may overlap
      each other) -/
  apartP : ∀ c, c < 6 → c ≠ «p» → Apart env «p» c
  apartS : ∀ c, c < 6 → c ≠ «s» → Apart env «s» c

section
variable {env : BufEnv} {mem : Memory} {mp n jobs : U32}

/-- The launch contract gives every job its thread contract. -/
theorem Contract.ok (c : Contract env mem n jobs) {t : U32} (ht : t.toNat < jobs.toNat) :
    (job env mem mp n t).Ok where
  valid := c.valid
  idxA := Nat.lt_of_lt_of_le ht c.lenA
  idxB := Nat.lt_of_lt_of_le ht c.lenB
  idxD := Nat.lt_of_lt_of_le ht c.lenD
  lenM := c.lenM
  slotA := c.slotA t ht
  slotB := c.slotB t ht
  slotD := c.slotD t ht
  lenP := c.lenP
  scratch := Nat.le_trans (Nat.mul_le_mul_right _ ht) c.lenS
  te32 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ht) c.s32
  neA := c.neA t t ht ht
  neB := c.neB t t ht ht
  apartPS := c.apartP 5 (by decide) (by decide)
  apartPM := c.apartP 4 (by decide) (by decide)
  apartSM := c.apartS 4 (by decide) (by decide)

/-- No job stores an input of any job, its own included. -/
theorem Contract.wr_not_in (c : Contract env mem n jobs) {t u : U32}
    (ht : t.toNat < jobs.toNat) (hu : u.toNat < jobs.toNat) {x : Addr}
    (hx : (job env mem mp n t).Wr x) : ¬ (job env mem mp n u).In x := by
  have okt : (job env mem mp n t).Ok := c.ok ht
  have oku : (job env mem mp n u).Ok := c.ok hu
  rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · -- a destination limb
    rintro (e | e | e | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩)
    · exact okt.spanD.apart (c.apartP 1 (by decide) (by decide)) hj oku.idxA e
    · exact okt.spanD.apart (c.apartP 2 (by decide) (by decide)) hj oku.idxB e
    · exact okt.spanD.apart (c.apartP 3 (by decide) (by decide)) hj oku.idxD e
    · refine okt.spanD.ne c.valid (by decide) oku.spanA hj hk ?_ e
      rw [okt.od_toNat, oku.oa_toNat]
      exact slot_ne (fun e => c.neA t u ht hu (BitVec.eq_of_toNat_eq e)) hj hk
    · refine okt.spanD.ne c.valid (by decide) oku.spanB hj hk ?_ e
      rw [okt.od_toNat, oku.ob_toNat]
      exact slot_ne (fun e => c.neB t u ht hu (BitVec.eq_of_toNat_eq e)) hj hk
    · exact okt.spanD.apart (c.apartP 4 (by decide) (by decide)) hj (oku.spanM.inb hk) e
  · -- a scratch word
    rintro (e | e | e | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩)
    · exact okt.spanS.apart (c.apartS 1 (by decide) (by decide)) hj oku.idxA e
    · exact okt.spanS.apart (c.apartS 2 (by decide) (by decide)) hj oku.idxB e
    · exact okt.spanS.apart (c.apartS 3 (by decide) (by decide)) hj oku.idxD e
    · exact okt.spanS.apart (c.apartS 0 (by decide) (by decide)) hj (oku.spanA.inb hk) e
    · exact okt.spanS.apart (c.apartS 0 (by decide) (by decide)) hj (oku.spanB.inb hk) e
    · exact okt.spanS.apart (c.apartS 4 (by decide) (by decide)) hj (oku.spanM.inb hk) e

/-- A job stores no cell that a different job loads or stores. -/
theorem Contract.wr_disjoint (c : Contract env mem n jobs) {t u : U32}
    (ht : t.toNat < jobs.toNat) (hu : u.toNat < jobs.toNat) (hne : t ≠ u) {x : Addr}
    (hx : (job env mem mp n t).Wr x) :
    ¬ (job env mem mp n u).Rd x ∧ ¬ (job env mem mp n u).Wr x := by
  have okt : (job env mem mp n t).Ok := c.ok ht
  have oku : (job env mem mp n u).Ok := c.ok hu
  have scr : ∀ j k, j < n.toNat + 1 → k < n.toNat + 1 →
      env.addr «s» ((job env mem mp n t).os + BitVec.ofNat 32 j) ≠
        env.addr «s» ((job env mem mp n u).os + BitVec.ofNat 32 k) := by
    intro j k hj hk
    refine okt.spanS.ne c.valid (by decide) oku.spanS hj hk ?_
    rw [okt.os_toNat, oku.os_toNat]
    exact slot_ne (fun e => hne (BitVec.eq_of_toNat_eq e)) hj hk
  refine ⟨fun hr => ?_, fun hw => ?_⟩
  · rcases hr with hin | ⟨k, hk, e⟩
    · exact c.wr_not_in ht hu hx hin
    · rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact okt.spanD.apart (c.apartP 5 (by decide) (by decide)) hj (oku.spanS.inb hk) e
      · exact scr j k hj hk e
  · rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rcases hw with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
      · refine okt.spanD.ne c.valid (by decide) oku.spanD hj hk ?_ e
        rw [okt.od_toNat, oku.od_toNat]
        exact slot_ne (fun e => hne (c.injD t u ht hu (BitVec.eq_of_toNat_eq e))) hj hk
      · exact okt.spanD.apart (c.apartP 5 (by decide) (by decide)) hj (oku.spanS.inb hk) e
    · rcases hw with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
      · exact okt.spanS.apart (c.apartS 0 (by decide) (by decide)) hj (oku.spanD.inb hk) e
      · exact scr j k hj hk e

end

/-- The compiler's kernel refers only to its declared variables and buffers. -/
theorem wf : kernel.wf = true := by decide

/-- Every interleaving of the launch `L₀` of the threads `S` has at most
    `bound` steps and is complete (every thread executed `ret`) or can take
    another step, and every complete interleaving ends in a state
    satisfying `good`. -/
def Outcome (S : Nat → System Thread) (N : Nat) (L₀ : Launch Thread)
    (good : Launch Thread → Prop) : Prop :=
  ∃ bound, ∀ {steps : Nat} {L : Launch Thread}, LSteps S N steps L₀ L →
    steps ≤ bound ∧
    ((∀ i, i < N → (L.thr i).halted = true) ∨ ∃ L', LStep S N L L') ∧
    ((∀ i, i < N → (L.thr i).halted = true) → good L)

theorem Outcome.mono {S : Nat → System Thread} {N : Nat} {L₀ : Launch Thread}
    {good good' : Launch Thread → Prop} (h : Outcome S N L₀ good)
    (hg : ∀ L, good L → good' L) : Outcome S N L₀ good' := by
  obtain ⟨bound, hl⟩ := h
  exact ⟨bound, fun hs => ⟨(hl hs).1, (hl hs).2.1, fun done => hg _ ((hl hs).2.2 done)⟩⟩

/-- **Launch level, exact.** Let `N` threads with pairwise different
    `(tx, ty)` start at the entry of the lowered `MontMul` with the buffer
    bases of `env` and the scalar parameters `mp`, `n`, `jobs`, in a memory
    that satisfies the launch contract. Then every interleaving of PTX
    steps terminates (`Outcome`), and in every complete one

    * for each thread with `ty = 0` and `tx < jobs`, the destination slot
      `d[tx]` holds, limb for limb, the destination result of
      `montMulCore` on the initial contents of slots `a[tx]`, `b[tx]`, of
      `m`, of the thread's scratch and of the destination slot;
    * every cell outside the destination slots and scratch regions of the
      jobs is unchanged, in particular
    * every input of every job (its entries of `a`, `b`, `d`, its source
      slots, the modulus). -/
theorem launch_exact {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread}
    (ready : kernel.Ready env cfg N L₀) {mp n jobs : U32}
    (params : ∀ i, i < N →
      (cfg i).param32 6 = mp ∧ (cfg i).param32 7 = n ∧ (cfg i).param32 8 = jobs)
    (contract : Contract env L₀.mem n jobs)
    (distinct : ∀ i j, i < N → j < N → i ≠ j →
      ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty)) :
    Outcome (kernel.threads cfg) N L₀ (fun L =>
      (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < jobs.toNat →
        ∀ k, k < n.toNat →
          slot env L.mem n (L₀.mem (env.addr «d» (cfg i).tx)) k =
            (montMulCore (slot env L₀.mem n (L₀.mem (env.addr «a» (cfg i).tx)))
              (slot env L₀.mem n (L₀.mem (env.addr «b» (cfg i).tx))) (modulus env L₀.mem)
              mp n.toNat (limbs env L₀.mem «s» ((cfg i).tx * (n + 1)))
              (slot env L₀.mem n (L₀.mem (env.addr «d» (cfg i).tx)))).2 k) ∧
      (∀ x, (∀ t : U32, t.toNat < jobs.toNat → ¬ (job env L₀.mem mp n t).Wr x) →
        L.mem x = L₀.mem x) ∧
      (∀ t : U32, t.toNat < jobs.toNat → ∀ x, (job env L₀.mem mp n t).In x →
        L.mem x = L₀.mem x)) := by
  have alone : ∀ i, i < N → kernel.Alone env cfg L₀
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < jobs.toNat) ∧
        (job env L₀.mem mp n (cfg i).tx).Rd x)
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < jobs.toNat) ∧
        (job env L₀.mem mp n (cfg i).tx).Wr x)
      (fun i μ =>
        ((cfg i).ty = 0 → (cfg i).tx.toNat < jobs.toNat →
          (job env L₀.mem mp n (cfg i).tx).Mem
            (montMulCore (job env L₀.mem mp n (cfg i).tx).A (job env L₀.mem mp n (cfg i).tx).B
              (job env L₀.mem mp n (cfg i).tx).M mp n.toNat (job env L₀.mem mp n (cfg i).tx).S0
              (job env L₀.mem mp n (cfg i).tx).D0).1
            (montMulCore (job env L₀.mem mp n (cfg i).tx).A (job env L₀.mem mp n (cfg i).tx).B
              (job env L₀.mem mp n (cfg i).tx).M mp n.toNat (job env L₀.mem mp n (cfg i).tx).S0
              (job env L₀.mem mp n (cfg i).tx).D0).2 μ) ∧
        (¬ ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < jobs.toNat) → μ = L₀.mem)) i := by
    intro i hi
    obtain ⟨h6, h7, h8⟩ := params i hi
    exact Kernel.Alone.of_triple
      (body_triple (job env L₀.mem mp n (cfg i).tx) (cfg i).ty jobs
        (fun _ hx => contract.ok hx)) ⟨rfl, rfl, h6, h7, h8, rfl⟩
  have disjoint : Disjoint N
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < jobs.toNat) ∧
        (job env L₀.mem mp n (cfg i).tx).Rd x)
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < jobs.toNat) ∧
        (job env L₀.mem mp n (cfg i).tx).Wr x) := by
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
  have frame : ∀ x, (∀ t : U32, t.toNat < jobs.toNat → ¬ (job env L₀.mem mp n t).Wr x) →
      L.mem x = L₀.mem x :=
    fun x hx => hframe x (fun i _ ⟨⟨_, xi⟩, hw⟩ => hx (cfg i).tx xi hw)
  refine ⟨fun i hi hy hx k hk => ?_, frame, fun t ht x hin => ?_⟩
  · obtain ⟨μ, ⟨hq, -⟩, hagree⟩ := hres i hi
    exact (hagree _ (.inr ⟨⟨hy, hx⟩, Job.wrD (J := job env L₀.mem mp n (cfg i).tx) hk⟩)).trans
      ((hq hy hx).dest k hk)
  · exact frame x (fun u hu hw => contract.wr_not_in hu ht hw hin)

/-- In memory `μ'` the destination slot of job `t` is the Montgomery
    product of its source slots in memory `μ`. With `A`, `B` the values of
    slots `a[t]`, `b[t]`, `M` the value of `m` and `R = 2^(32n)`, the value
    `r` of slot `d[t]` satisfies `r < M` and `r·R ≡ A·B (mod M)`, that is
    `r = A·B·R⁻¹ mod M` for `R⁻¹ = ((M+1)/2)^(32n)`, `R·R⁻¹ ≡ 1 (mod M)`. -/
structure Product (env : BufEnv) (μ μ' : Memory) (n t : U32) : Prop where
  reduced : val (slot env μ' n (μ (env.addr «d» t))) n.toNat < val (modulus env μ) n.toNat
  mulR : val (slot env μ' n (μ (env.addr «d» t))) n.toNat * 2^(32 * n.toNat) %
      val (modulus env μ) n.toNat =
    val (slot env μ n (μ (env.addr «a» t))) n.toNat *
      val (slot env μ n (μ (env.addr «b» t))) n.toNat % val (modulus env μ) n.toNat
  eq : val (slot env μ' n (μ (env.addr «d» t))) n.toNat =
    val (slot env μ n (μ (env.addr «a» t))) n.toNat *
      val (slot env μ n (μ (env.addr «b» t))) n.toNat *
      invPow2 (val (modulus env μ) n.toNat) (32 * n.toNat) % val (modulus env μ) n.toNat
  inv : 2^(32 * n.toNat) * invPow2 (val (modulus env μ) n.toNat) (32 * n.toNat) %
      val (modulus env μ) n.toNat = 1 % val (modulus env μ) n.toNat

/-- **MontMul, launch level.** Hypotheses: `N` threads with pairwise
    different `(tx, ty)` at the entry of the lowered kernel (`ready`), all
    passed the buffer bases of `env` and the scalars `mp`, `n`, `jobs`
    (`params`); the launch contract on the initial memory (`contract`:
    valid buffers, lengths, u32 ranges, slot numbers inside `p`, `d`
    injective and disjoint from every `a[u]`, `b[u]`, and `p`, `s`
    overlapping no other buffer); `m·mp ≡ -1 (mod 2^32)`; and for every job
    the product of its operands below `m·R`, `R = 2^(32n)`.

    Conclusion: every interleaving of the PTX threads terminates without
    getting stuck, and every complete one leaves, for each thread with
    `ty = 0` and `tx < jobs`, the Montgomery product of slots `a[tx]`,
    `b[tx]` in slot `d[tx]`; no cell outside the jobs' destination slots
    and scratch regions is changed, in particular no input of any job. -/
theorem launch {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread}
    (ready : kernel.Ready env cfg N L₀) {mp n jobs : U32}
    (params : ∀ i, i < N →
      (cfg i).param32 6 = mp ∧ (cfg i).param32 7 = n ∧ (cfg i).param32 8 = jobs)
    (contract : Contract env L₀.mem n jobs)
    (distinct : ∀ i j, i < N → j < N → i ≠ j →
      ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty))
    (hinv : val (modulus env L₀.mem) n.toNat * mp.toNat % 2^32 = 2^32 - 1)
    (hprod : ∀ t : U32, t.toNat < jobs.toNat →
      val (slot env L₀.mem n (L₀.mem (env.addr «a» t))) n.toNat *
        val (slot env L₀.mem n (L₀.mem (env.addr «b» t))) n.toNat <
      val (modulus env L₀.mem) n.toNat * 2^(32 * n.toNat)) :
    Outcome (kernel.threads cfg) N L₀ (fun L =>
      (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < jobs.toNat →
        Product env L₀.mem L.mem n (cfg i).tx) ∧
      (∀ x, (∀ t : U32, t.toNat < jobs.toNat → ¬ (job env L₀.mem mp n t).Wr x) →
        L.mem x = L₀.mem x) ∧
      (∀ t : U32, t.toNat < jobs.toNat → ∀ x, (job env L₀.mem mp n t).In x →
        L.mem x = L₀.mem x)) := by
  refine (launch_exact ready params contract distinct).mono ?_
  intro L ⟨hexact, hframe, hin⟩
  refine ⟨fun i hi hy hx => ?_, hframe, hin⟩
  have e := Arith.Mont.Summary.montmul_endpoint
    (slot env L₀.mem n (L₀.mem (env.addr «a» (cfg i).tx)))
    (slot env L₀.mem n (L₀.mem (env.addr «b» (cfg i).tx))) (modulus env L₀.mem) mp n.toNat
    (limbs env L₀.mem «s» ((cfg i).tx * (n + 1)))
    (slot env L₀.mem n (L₀.mem (env.addr «d» (cfg i).tx))) hinv (hprod _ hx)
  have hv := Arith.Mont.val_congr (hexact i hi hy hx)
  exact ⟨by rw [hv]; exact e.1, by rw [hv]; exact e.2.1, by rw [hv]; exact e.2.2.1, e.2.2.2⟩

/-! ### The compiler's kernel -/

/-- The kernel registered under the name `"MontMul"` is the syntax tree
    these theorems are about. -/
theorem lookup_eq : lookup "MontMul" = some kernel :=
  lookup_complete (k := kernel) (by simp [registry])

/-- The byte compiler asked for `"MontMul"` succeeds only on the Go
    spelling of `kernel`, and its output is the rendering of the lowering
    of `kernel`, the code that the threads of `launch` execute
    (`kernel.threads cfg i = Ptx.system (lowerKernel kernel) (cfg i)`). -/
theorem compiled {source target : ByteArray}
    (h : compileKern "MontMul" source = some target) :
    source = canonicalGo kernel ∧ target = canonicalPtx kernel := by
  obtain ⟨k, hk, hname, -, hs, ht, -⟩ := compileKern_sound h
  have e : some k = some kernel := by rw [← lookup_complete hk, hname, lookup_eq]
  injection e with e
  subst e
  exact ⟨hs, ht⟩

/-- **MontMul, end to end.** For every successful compilation of the
    name `"MontMul"`: the source is the Go spelling of a kernel `k`, the
    target is the rendering of `lowerKernel k`, and every launch of the
    threads `Ptx.system (lowerKernel k) (cfg i)` under the hypotheses of
    `launch` has the outcome of `launch`. -/
theorem compiled_launch {source target : ByteArray}
    (h : compileKern "MontMul" source = some target) :
    ∃ k : Kernel, source = k.go.toUTF8 ∧ target = k.ptx.toUTF8 ∧
      ∀ {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread} {mp n jobs : U32},
        k.Ready env cfg N L₀ →
        (∀ i, i < N →
          (cfg i).param32 6 = mp ∧ (cfg i).param32 7 = n ∧ (cfg i).param32 8 = jobs) →
        Contract env L₀.mem n jobs →
        (∀ i j, i < N → j < N → i ≠ j →
          ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty)) →
        val (modulus env L₀.mem) n.toNat * mp.toNat % 2^32 = 2^32 - 1 →
        (∀ t : U32, t.toNat < jobs.toNat →
          val (slot env L₀.mem n (L₀.mem (env.addr «a» t))) n.toNat *
            val (slot env L₀.mem n (L₀.mem (env.addr «b» t))) n.toNat <
          val (modulus env L₀.mem) n.toNat * 2^(32 * n.toNat)) →
        Outcome (fun i => system (lowerKernel k) (cfg i)) N L₀ (fun L =>
          (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < jobs.toNat →
            Product env L₀.mem L.mem n (cfg i).tx) ∧
          (∀ x, (∀ t : U32, t.toNat < jobs.toNat → ¬ (job env L₀.mem mp n t).Wr x) →
            L.mem x = L₀.mem x) ∧
          (∀ t : U32, t.toNat < jobs.toNat → ∀ x, (job env L₀.mem mp n t).In x →
            L.mem x = L₀.mem x)) :=
  ⟨kernel, (compiled h).1, (compiled h).2,
    fun ready params contract distinct hinv hprod =>
      launch ready params contract distinct hinv hprod⟩

end Kern.MontMul
