import Proofs.Kern.Kernels.MillerRabinBody
import Proofs.Kern.Kernels.MontMulOutcome
import Proofs.Kern.Compile
import Proofs.Arith.Mont.Summary

/-! `MillerRabin` end to end: from the bytes the compiler accepts to the
verdicts a launch of its PTX leaves in memory.

    func MillerRabin(tx, ty uint32, v, p, c, s []uint32, n, pairs uint32)

1. `body_triple` (`MillerRabinBody.lean`): one thread of the Go-subset body
   stores in `v[tx]` exactly the word `Arith.Mont.millerRabin` computes,
   with the kernel's own multiply step, on the limbs of its pair record and
   of the candidate record the pair names, inside its footprint, without a
   bounds fault.
2. `launch_exact`: under the launch contract (`Contract`, layout only),
   every interleaving of the PTX threads of the lowered kernel terminates,
   and every complete one leaves in `v[tx]`, for each working thread, the
   model's word (`verdict`) and changes nothing outside the working
   threads' scratch regions and verdict cells. Pairs may name the same
   candidate record: `p` and `c` are only read.
3. `launch`: for each pair whose records meet the arithmetic contract
   (`Record`), that word is 1 if the round `(*millerRabin).round` of
   `src/math/big/prime.go` passes and 0 otherwise
   (`Arith.Mont.Summary.millerrabin_endpoint`).
4. `compiled`, `compiled_launch`: the kernel is the one the byte compiler
   compiles under the name `"MillerRabin"`, and the threads of the launch
   run the code whose rendering is the compiler's output.

No primality claim is made, and nothing is said about a physical GPU: the
statements are about the PTX semantics of `Proofs/Kern/Ptx.lean`. -/
namespace Kern.MillerRabin
open Ptx Kern.Mont Ast.MillerRabin
open Arith.Mont (Limbs val montMulCore millerRabin scalarRound)

/-- Pair `t` of a launch that starts from memory `mem`. -/
def job (env : BufEnv) (mem : Memory) (n t : U32) : Job := ⟨env, mem, t, n⟩

/-! Pair record `t` of `p` in memory `μ`, at `p[t*(n+1):]`: the number of a
candidate, then the base. The record of that candidate, at `c[i*(4n+2):]`
for candidate number `i`: `N`, `R² mod N`, `R mod N`, `q`, `mp` and `k`. -/

def candidate (env : BufEnv) (μ : Memory) (n t : U32) : U32 := μ (env.addr «p» (t * (n + 1)))
def base (env : BufEnv) (μ : Memory) (n t : U32) : Limbs := limbs env μ «p» (t * (n + 1) + 1)
def modulus (env : BufEnv) (μ : Memory) (n t : U32) : Limbs :=
  limbs env μ «c» (candidate env μ n t * (n * 4 + 2))
def rsquare (env : BufEnv) (μ : Memory) (n t : U32) : Limbs :=
  limbs env μ «c» (candidate env μ n t * (n * 4 + 2) + n)
def rone (env : BufEnv) (μ : Memory) (n t : U32) : Limbs :=
  limbs env μ «c» (candidate env μ n t * (n * 4 + 2) + n + n)
def oddpart (env : BufEnv) (μ : Memory) (n t : U32) : Limbs :=
  limbs env μ «c» (candidate env μ n t * (n * 4 + 2) + n + n + n)
def mpWord (env : BufEnv) (μ : Memory) (n t : U32) : U32 :=
  μ (env.addr «c» (candidate env μ n t * (n * 4 + 2) + n + n + n + n))
def kWord (env : BufEnv) (μ : Memory) (n t : U32) : U32 :=
  μ (env.addr «c» (candidate env μ n t * (n * 4 + 2) + n + n + n + n + 1))

/-- The word the arithmetic model computes for pair `t` from memory `μ`:
    `millerRabin`, with the kernel's multiply step for the candidate's `N`
    and `mp`, on the pair's base, the candidate record and the scratch of
    thread `t` as found. -/
def verdict (env : BufEnv) (μ : Memory) (n t : U32) : U32 :=
  millerRabin (fun a b s d => montMulCore a b (modulus env μ n t) (mpWord env μ n t) n.toNat s d)
    (base env μ n t) (rsquare env μ n t) (rone env μ n t) (oddpart env μ n t) (modulus env μ n t)
    (kWord env μ n t) n.toNat (job env μ n t).sl0

/-- The launch contract of `MillerRabin`: layout only. It mentions memory
    only through the candidate numbers of the pair records (`cand`). -/
structure Contract (env : BufEnv) (mem : Memory) (n pairs : U32) : Prop where
  /-- the four buffers are 4-aligned and do not wrap the address space -/
  valid : env.Valid 4
  /-- `v` has a word, `p` a record of `n+1` words and `s` a scratch of
      `5n+1` words per pair -/
  lenV : pairs.toNat ≤ env.len «v»
  lenP : pairs.toNat * (n.toNat + 1) ≤ env.len «p»
  lenS : pairs.toNat * (5 * n.toNat + 1) ≤ env.len «s»
  /-- every pair names a candidate record of `4n+2` words inside `c` -/
  cand : ∀ t : U32, t.toNat < pairs.toNat →
    ((candidate env mem n t).toNat + 1) * (4 * n.toNat + 2) ≤ env.len «c»
  /-- the u32 indices do not wrap -/
  p32 : env.len «p» ≤ 2^32
  c32 : env.len «c» ≤ 2^32
  s32 : env.len «s» < 2^32
  /-- the written buffers `v` and `s` overlap no other buffer; `p` and
      `c`, which are only read, may overlap each other -/
  apartVP : Apart env «v» «p»
  apartVC : Apart env «v» «c»
  apartVS : Apart env «v» «s»
  apartSP : Apart env «s» «p»
  apartSC : Apart env «s» «c»

section
variable {env : BufEnv} {mem : Memory} {n pairs : U32}

/-- The launch contract gives every pair its thread contract. -/
theorem Contract.ok (ct : Contract env mem n pairs) {t : U32} (ht : t.toNat < pairs.toNat) :
    (job env mem n t).Ok where
  valid := ct.valid
  lenV := Nat.lt_of_lt_of_le ht ct.lenV
  lenP := Nat.le_trans (Nat.mul_le_mul_right _ ht) ct.lenP
  lenC := ct.cand t ht
  lenS := Nat.le_trans (Nat.mul_le_mul_right _ ht) ct.lenS
  p32 := ct.p32
  c32 := ct.c32
  s32 := ct.s32
  apartSP := ct.apartSP
  apartSC := ct.apartSC

/-- No pair stores a cell of `p`. -/
theorem Contract.wr_not_p (ct : Contract env mem n pairs) {t : U32} (ht : t.toNat < pairs.toNat)
    {x : Addr} (hx : (job env mem n t).Wr x) {i : U32} (hi : i.toNat < env.len «p») :
    x ≠ env.addr «p» i := by
  rcases hx with ⟨j, hj, rfl⟩ | rfl
  · exact (ct.ok ht).spanS.apart ct.apartSP hj hi
  · exact ct.apartVP _ _ (Nat.lt_of_lt_of_le ht ct.lenV) hi

/-- No pair stores a cell of `c`. -/
theorem Contract.wr_not_c (ct : Contract env mem n pairs) {t : U32} (ht : t.toNat < pairs.toNat)
    {x : Addr} (hx : (job env mem n t).Wr x) {i : U32} (hi : i.toNat < env.len «c») :
    x ≠ env.addr «c» i := by
  rcases hx with ⟨j, hj, rfl⟩ | rfl
  · exact (ct.ok ht).spanS.apart ct.apartSC hj hi
  · exact ct.apartVC _ _ (Nat.lt_of_lt_of_le ht ct.lenV) hi

/-- A pair stores no cell that a different pair loads or stores. The
    candidate records, which different pairs may share, are not stored. -/
theorem Contract.wr_disjoint (ct : Contract env mem n pairs) {t u : U32}
    (ht : t.toNat < pairs.toNat) (hu : u.toNat < pairs.toNat) (hne : t ≠ u) {x : Addr}
    (hx : (job env mem n t).Wr x) :
    ¬ (job env mem n u).Rd x ∧ ¬ (job env mem n u).Wr x := by
  have okt : (job env mem n t).Ok := ct.ok ht
  have oku : (job env mem n u).Ok := ct.ok hu
  have hvt : t.toNat < env.len «v» := Nat.lt_of_lt_of_le ht ct.lenV
  have hvu : u.toNat < env.len «v» := Nat.lt_of_lt_of_le hu ct.lenV
  -- the scratch of `u` is not written by `t`
  have scr : ¬ (job env mem n u).Scr x := by
    rintro ⟨k, hk, e⟩
    rcases hx with ⟨j, hj, rfl⟩ | rfl
    · refine okt.spanS.ne ct.valid (by decide) oku.spanS hj hk ?_ e
      rw [okt.sx_toNat, oku.sx_toNat]
      exact slot_ne (fun e => hne (BitVec.eq_of_toNat_eq e)) hj hk
    · exact ct.apartVS _ _ hvt (oku.spanS.inb hk) e
  refine ⟨fun hr => ?_, fun hw => ?_⟩
  · rcases hr with ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | hs
    · exact ct.wr_not_p ht hx (oku.spanP.inb hk) e
    · exact ct.wr_not_c ht hx (oku.spanC.inb hk) e
    · exact scr hs
  · rcases hw with hs | e
    · exact scr hs
    · rcases hx with ⟨j, hj, rfl⟩ | rfl
      · exact ct.apartVS _ _ hvu (okt.spanS.inb hj) e.symm
      · exact hne (env.addr_inj ct.valid (by decide) hvt hvu e)

end

/-- The compiler's kernel refers only to its declared variables and buffers. -/
theorem wf : kernel.wf = true := by decide

/-- **Launch level, exact.** Let `N` threads with pairwise different
    `(tx, ty)` start at the entry of the lowered `MillerRabin` with the
    buffer bases of `env` and the scalar parameters `n`, `pairs`, under the
    launch contract. Then every interleaving of PTX steps terminates
    (`Outcome`), and in every complete one

    * for each thread with `ty = 0` and `tx < pairs`, `v[tx]` holds the
      word `millerRabin` computes, with the kernel's multiply step, on the
      initial contents of pair record `tx`, of the candidate record it
      names and of the thread's scratch;
    * every cell outside the scratch regions and verdict cells of those
      threads is unchanged, in particular
    * every cell of `p` and of `c`. -/
theorem launch_exact {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread}
    (ready : kernel.Ready env cfg N L₀) {n pairs : U32}
    (params : ∀ i, i < N → (cfg i).param32 4 = n ∧ (cfg i).param32 5 = pairs)
    (contract : Contract env L₀.mem n pairs)
    (distinct : ∀ i j, i < N → j < N → i ≠ j →
      ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty)) :
    Outcome (kernel.threads cfg) N L₀ (fun L =>
      (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < pairs.toNat →
        L.mem (env.addr «v» (cfg i).tx) = verdict env L₀.mem n (cfg i).tx) ∧
      (∀ x, (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < pairs.toNat →
          ¬ (job env L₀.mem n (cfg i).tx).Wr x) → L.mem x = L₀.mem x) ∧
      (∀ i : U32, i.toNat < env.len «p» → L.mem (env.addr «p» i) = L₀.mem (env.addr «p» i)) ∧
      (∀ i : U32, i.toNat < env.len «c» → L.mem (env.addr «c» i) = L₀.mem (env.addr «c» i))) := by
  have alone : ∀ i, i < N → kernel.Alone env cfg L₀
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < pairs.toNat) ∧
        (job env L₀.mem n (cfg i).tx).Rd x)
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < pairs.toNat) ∧
        (job env L₀.mem n (cfg i).tx).Wr x)
      (fun i μ =>
        ((cfg i).ty = 0 → (cfg i).tx.toNat < pairs.toNat →
          μ (env.addr «v» (cfg i).tx) = (job env L₀.mem n (cfg i).tx).verdict ∧
          ∀ x, ¬ (job env L₀.mem n (cfg i).tx).Wr x → μ x = L₀.mem x) ∧
        (¬ ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < pairs.toNat) → μ = L₀.mem)) i := by
    intro i hi
    obtain ⟨h4, h5⟩ := params i hi
    exact Kernel.Alone.of_triple
      (body_triple (job env L₀.mem n (cfg i).tx) (cfg i).ty pairs
        (fun _ hx => contract.ok hx)) ⟨rfl, rfl, h4, h5, rfl⟩
  have disjoint : Disjoint N
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < pairs.toNat) ∧
        (job env L₀.mem n (cfg i).tx).Rd x)
      (fun i x => ((cfg i).ty = 0 ∧ (cfg i).tx.toNat < pairs.toNat) ∧
        (job env L₀.mem n (cfg i).tx).Wr x) := by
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
  have frame : ∀ x, (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < pairs.toNat →
      ¬ (job env L₀.mem n (cfg i).tx).Wr x) → L.mem x = L₀.mem x :=
    fun x hx => hframe x (fun i hi ⟨⟨yi, xi⟩, hw⟩ => hx i hi yi xi hw)
  refine ⟨fun i hi hy hx => ?_, frame, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨μ, ⟨hq, -⟩, hagree⟩ := hres i hi
    exact (hagree _ (.inr ⟨⟨hy, hx⟩, Job.wrV⟩)).trans (hq hy hx).1
  · exact frame _ (fun j _ _ xj hw => contract.wr_not_p xj hw hi rfl)
  · exact frame _ (fun j _ _ xj hw => contract.wr_not_c xj hw hi rfl)

/-- The arithmetic contract of pair `t` in memory `μ`: with `N` the
    candidate the pair names and `R = 2^(32n)`, `N·mp ≡ -1 (mod 2^32)` (so
    `N` is odd), `N ≥ 3`, the base is below `N`, the record's constants are
    `R² mod N` and `R mod N`, `k ≥ 1`, and the operation count `64n + k` is
    a u32. Nothing is asked of `q`. -/
structure Record (env : BufEnv) (μ : Memory) (n t : U32) : Prop where
  inv : val (modulus env μ n t) n.toNat * (mpWord env μ n t).toNat % 2^32 = 2^32 - 1
  three : 3 ≤ val (modulus env μ n t) n.toNat
  reduced : val (base env μ n t) n.toNat < val (modulus env μ n t) n.toNat
  rsq : val (rsquare env μ n t) n.toNat =
    2^(32 * n.toNat) * 2^(32 * n.toNat) % val (modulus env μ n t) n.toNat
  one : val (rone env μ n t) n.toNat = 2^(32 * n.toNat) % val (modulus env μ n t) n.toNat
  k1 : 1 ≤ (kWord env μ n t).toNat
  ops32 : 64 * n.toNat + (kWord env μ n t).toNat < 2^32

/-- **MillerRabin, launch level.** Hypotheses: `N` threads with pairwise
    different `(tx, ty)` at the entry of the lowered kernel (`ready`), all
    passed the buffer bases of `env` and the scalars `n`, `pairs`
    (`params`); and the launch contract (`contract`: valid buffers, `v` and
    `s` overlapping no other buffer, lengths, u32 ranges, every candidate
    number naming a record inside `c`).

    Conclusion: every interleaving of the PTX threads terminates without
    getting stuck, and every complete one leaves, for each thread with
    `ty = 0` and `tx < pairs` whose pair meets its arithmetic contract in
    the initial memory (`Record`), `v[tx] = 1` if the round
    `(*millerRabin).round` of `prime.go` (`scalarRound`) passes for the
    pair's candidate `N`, base `x`, and the record's `q` and `k`, and
    `v[tx] = 0` otherwise; no cell outside the working threads' scratch
    regions and verdict cells is changed, in particular no cell of `p` or
    `c`. -/
theorem launch {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread}
    (ready : kernel.Ready env cfg N L₀) {n pairs : U32}
    (params : ∀ i, i < N → (cfg i).param32 4 = n ∧ (cfg i).param32 5 = pairs)
    (contract : Contract env L₀.mem n pairs)
    (distinct : ∀ i j, i < N → j < N → i ≠ j →
      ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty)) :
    Outcome (kernel.threads cfg) N L₀ (fun L =>
      (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < pairs.toNat →
        Record env L₀.mem n (cfg i).tx →
        L.mem (env.addr «v» (cfg i).tx) =
          if scalarRound (val (modulus env L₀.mem n (cfg i).tx) n.toNat)
              (val (base env L₀.mem n (cfg i).tx) n.toNat)
              (val (oddpart env L₀.mem n (cfg i).tx) n.toNat)
              (kWord env L₀.mem n (cfg i).tx).toNat then 1 else 0) ∧
      (∀ x, (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < pairs.toNat →
          ¬ (job env L₀.mem n (cfg i).tx).Wr x) → L.mem x = L₀.mem x) ∧
      (∀ i : U32, i.toNat < env.len «p» → L.mem (env.addr «p» i) = L₀.mem (env.addr «p» i)) ∧
      (∀ i : U32, i.toNat < env.len «c» → L.mem (env.addr «c» i) = L₀.mem (env.addr «c» i))) := by
  refine (launch_exact ready params contract distinct).mono ?_
  intro L ⟨hexact, hframe, hp, hc⟩
  refine ⟨fun i hi hy hx r => ?_, hframe, hp, hc⟩
  rw [hexact i hi hy hx]
  exact Arith.Mont.Summary.millerrabin_endpoint (modulus env L₀.mem n (cfg i).tx)
    (base env L₀.mem n (cfg i).tx) (rsquare env L₀.mem n (cfg i).tx)
    (rone env L₀.mem n (cfg i).tx) (oddpart env L₀.mem n (cfg i).tx)
    (mpWord env L₀.mem n (cfg i).tx) (kWord env L₀.mem n (cfg i).tx) n.toNat
    (job env L₀.mem n (cfg i).tx).sl0 r.inv r.three r.reduced r.rsq r.one r.k1 r.ops32

/-! ### The compiler's kernel -/

/-- The kernel registered under the name `"MillerRabin"` is the syntax tree
    these theorems are about. -/
theorem lookup_eq : lookup "MillerRabin" = some kernel :=
  lookup_complete (k := kernel) (by simp [registry])

/-- The byte compiler asked for `"MillerRabin"` succeeds only on the Go
    spelling of `kernel`, and its output is the rendering of the lowering
    of `kernel`, the code that the threads of `launch` execute
    (`kernel.threads cfg i = Ptx.system (lowerKernel kernel) (cfg i)`). -/
theorem compiled {source target : ByteArray}
    (h : compileKern "MillerRabin" source = some target) :
    source = canonicalGo kernel ∧ target = canonicalPtx kernel := by
  obtain ⟨k, hk, hname, -, hs, ht, -⟩ := compileKern_sound h
  have e : some k = some kernel := by rw [← lookup_complete hk, hname, lookup_eq]
  injection e with e
  subst e
  exact ⟨hs, ht⟩

/-- **MillerRabin, end to end.** For every successful compilation of the
    name `"MillerRabin"`: the source is the Go spelling of a kernel `k`,
    the target is the rendering of `lowerKernel k`, and every launch of the
    threads `Ptx.system (lowerKernel k) (cfg i)` under the hypotheses of
    `launch` has the outcome of `launch`. -/
theorem compiled_launch {source target : ByteArray}
    (h : compileKern "MillerRabin" source = some target) :
    ∃ k : Kernel, source = k.go.toUTF8 ∧ target = k.ptx.toUTF8 ∧
      ∀ {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread} {n pairs : U32},
        k.Ready env cfg N L₀ →
        (∀ i, i < N → (cfg i).param32 4 = n ∧ (cfg i).param32 5 = pairs) →
        Contract env L₀.mem n pairs →
        (∀ i j, i < N → j < N → i ≠ j →
          ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty)) →
        Outcome (fun i => system (lowerKernel k) (cfg i)) N L₀ (fun L =>
          (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < pairs.toNat →
            Record env L₀.mem n (cfg i).tx →
            L.mem (env.addr «v» (cfg i).tx) =
              if scalarRound (val (modulus env L₀.mem n (cfg i).tx) n.toNat)
                  (val (base env L₀.mem n (cfg i).tx) n.toNat)
                  (val (oddpart env L₀.mem n (cfg i).tx) n.toNat)
                  (kWord env L₀.mem n (cfg i).tx).toNat then 1 else 0) ∧
          (∀ x, (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < pairs.toNat →
              ¬ (job env L₀.mem n (cfg i).tx).Wr x) → L.mem x = L₀.mem x) ∧
          (∀ i : U32, i.toNat < env.len «p» →
            L.mem (env.addr «p» i) = L₀.mem (env.addr «p» i)) ∧
          (∀ i : U32, i.toNat < env.len «c» →
            L.mem (env.addr «c» i) = L₀.mem (env.addr «c» i))) :=
  ⟨kernel, (compiled h).1, (compiled h).2,
    fun ready params contract distinct => launch ready params contract distinct⟩

end Kern.MillerRabin
