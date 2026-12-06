import Proofs.Kern.Preserve
import Proofs.Kern.Logic

/-! Launches of a lowered kernel.

The generic non-interference theorem of `Launch.lean` applied to PTX
threads of one kernel, with the solo runs supplied by the source
semantics through `Kernel.preserved`. A per-kernel proof therefore works
on the kernel body only: for each thread it shows that the body, run alone
from the launch's initial memory, terminates within a footprint and
establishes a result, and that the footprints of distinct threads do not
conflict. -/
namespace Kern
open Ptx

/-- The threads of a launch of `k`: thread `i` runs the lowered kernel
    under its own parameters and special registers. -/
def Kernel.threads (k : Kernel) (cfg : Nat → Config) (i : Nat) : System Thread :=
  system (lowerKernel k) (cfg i)

/-- Threads `0 .. N-1` are at the entry of the kernel and were passed the
    buffer bases of `env` as their device pointer parameters. -/
structure Kernel.Ready (k : Kernel) (env : BufEnv) (cfg : Nat → Config) (N : Nat)
    (L₀ : Launch Thread) : Prop where
  base : ∀ i, i < N → ∀ b, b < k.bufs.length → (cfg i).param64 b = env.base b
  pc : ∀ i, i < N → (L₀.thr i).pc = 0
  live : ∀ i, i < N → (L₀.thr i).halted = false

/-- Thread `i`'s body, alone from the initial memory of the launch, runs to
    completion loading only `R i` and storing only `W i`, and leaves a
    memory satisfying `Q i`. -/
def Kernel.Alone (k : Kernel) (env : BufEnv) (cfg : Nat → Config) (L₀ : Launch Thread)
    (R W : Nat → Addr → Prop) (Q : Nat → Memory → Prop) (i : Nat) : Prop :=
  ∃ tr σ', Runs env k.body (k.entry (cfg i) (L₀.thr i) L₀.mem) tr σ' ∧
    Within (R i) (W i) tr ∧ Q i σ'.mem

/-- A `Triple` about the body, for the entry state of thread `i`, is what
    `Kernel.Alone` asks for. -/
theorem Kernel.Alone.of_triple {k : Kernel} {env : BufEnv} {cfg : Nat → Config}
    {L₀ : Launch Thread} {R W : Nat → Addr → Prop} {Q : Nat → Memory → Prop} {i : Nat}
    {P : State → Prop} (h : Triple env (R i) (W i) P k.body (fun σ => Q i σ.mem))
    (hp : P (k.entry (cfg i) (L₀.thr i) L₀.mem)) : k.Alone env cfg L₀ R W Q i :=
  h _ hp

/-- No thread stores a cell that another thread loads or stores. -/
def Disjoint (N : Nat) (R W : Nat → Addr → Prop) : Prop :=
  ∀ i j, i < N → j < N → i ≠ j → ∀ a, W i a → ¬ R j a ∧ ¬ W j a

/-- The solo runs of the PTX threads, from the solo runs of the source. -/
theorem Kernel.solo (k : Kernel) (wf : k.wf = true) {env : BufEnv} {cfg : Nat → Config}
    {N : Nat} {L₀ : Launch Thread} (ready : k.Ready env cfg N L₀)
    {R W : Nat → Addr → Prop} {Q : Nat → Memory → Prop}
    (alone : ∀ i, i < N → k.Alone env cfg L₀ R W Q i) (disjoint : Disjoint N R W) :
    ∃ P : Solo (k.threads cfg) N L₀, P.R = R ∧ P.W = W ∧ ∀ i, i < N → Q i (P.fmem i) := by
  have key : ∀ i, ∃ p : Nat × Trace × Thread × Memory, i < N →
      (k.threads cfg i).Steps p.1 (L₀.thr i) L₀.mem p.2.1 p.2.2.1 p.2.2.2 ∧
      p.2.2.1.halted = true ∧ Within (R i) (W i) p.2.1 ∧ Q i p.2.2.2 := by
    intro i
    by_cases hi : i < N
    · obtain ⟨tr, σ', hr, hw, hq⟩ := alone i hi
      obtain ⟨t', ⟨n, hs⟩, hh, -, -⟩ :=
        k.preserved wf (ready.base i hi) (ready.pc i hi) (ready.live i hi) hr
      exact ⟨(n, tr, t', σ'.mem), fun _ => ⟨hs, hh, hw, hq⟩⟩
    · exact ⟨(0, [], L₀.thr i, L₀.mem), fun h => absurd h hi⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp key
  exact ⟨{ len := fun i => (f i).1, trace := fun i => (f i).2.1, final := fun i => (f i).2.2.1,
           fmem := fun i => (f i).2.2.2, R := R, W := W,
           run := fun i hi => (hf i hi).1, halted := fun i hi => (hf i hi).2.1,
           within := fun i hi => (hf i hi).2.2.1, disjoint := disjoint },
    rfl, rfl, fun i hi => (hf i hi).2.2.2⟩

/-- **Launch theorem.** Let `N` threads start at the entry of the lowering
    of a well-formed kernel with the buffer bases of `env` as parameters.
    Suppose each thread's body, alone from the initial memory, runs to
    completion without a bounds fault inside the footprint `R i`, `W i` and
    leaves a memory satisfying `Q i`, and no thread stores a cell another
    thread loads or stores. Then there is a bound such that every
    interleaving `L₀ → L` of PTX steps

    * has at most `bound` steps,
    * is complete or can be extended by a step, and
    * if complete (every thread executed `ret`), ends in a memory that for
      each thread `i` agrees on `R i ∪ W i` with a memory satisfying
      `Q i`, and equals the initial memory on every cell outside all
      `W i`. -/
theorem Kernel.launch (k : Kernel) (wf : k.wf = true) {env : BufEnv} {cfg : Nat → Config}
    {N : Nat} {L₀ : Launch Thread} (ready : k.Ready env cfg N L₀)
    {R W : Nat → Addr → Prop} {Q : Nat → Memory → Prop}
    (alone : ∀ i, i < N → k.Alone env cfg L₀ R W Q i) (disjoint : Disjoint N R W) :
    ∃ bound, ∀ {n : Nat} {L : Launch Thread}, LSteps (k.threads cfg) N n L₀ L →
      n ≤ bound ∧
      ((∀ i, i < N → (L.thr i).halted = true) ∨ ∃ L', LStep (k.threads cfg) N L L') ∧
      ((∀ i, i < N → (L.thr i).halted = true) →
        (∀ i, i < N → ∃ m, Q i m ∧ ∀ a, R i a ∨ W i a → L.mem a = m a) ∧
        (∀ a, (∀ i, i < N → ¬ W i a) → L.mem a = L₀.mem a)) := by
  obtain ⟨P, hR, hW, hQ⟩ := k.solo wf ready alone disjoint
  refine ⟨total N P.len, fun {n L} h => ⟨P.bounded h, P.progress h, fun done => ?_⟩⟩
  obtain ⟨-, -, hmem, hframe⟩ := P.complete h done
  subst hR hW
  exact ⟨fun i hi => ⟨P.fmem i, hQ i hi, hmem i hi⟩, hframe⟩

/-- Complete interleavings agree: same number of steps, same memory, same
    thread states. -/
theorem Kernel.launch_confluent (k : Kernel) (wf : k.wf = true) {env : BufEnv}
    {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread} (ready : k.Ready env cfg N L₀)
    {R W : Nat → Addr → Prop} {Q : Nat → Memory → Prop}
    (alone : ∀ i, i < N → k.Alone env cfg L₀ R W Q i) (disjoint : Disjoint N R W)
    {n n' : Nat} {L L' : Launch Thread}
    (h : LSteps (k.threads cfg) N n L₀ L) (done : ∀ i, i < N → (L.thr i).halted = true)
    (h' : LSteps (k.threads cfg) N n' L₀ L') (done' : ∀ i, i < N → (L'.thr i).halted = true) :
    n = n' ∧ L.mem = L'.mem ∧ ∀ i, i < N → L.thr i = L'.thr i := by
  obtain ⟨P, -, -, -⟩ := k.solo wf ready alone disjoint
  exact P.confluent h done h' done'

/-- Running the threads one after another, each to its `ret`, in any order
    that covers all of them, is a complete interleaving with the result of
    `Kernel.launch`. -/
theorem Kernel.launch_sequential (k : Kernel) (wf : k.wf = true) {env : BufEnv}
    {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread} (ready : k.Ready env cfg N L₀)
    {R W : Nat → Addr → Prop} {Q : Nat → Memory → Prop}
    (alone : ∀ i, i < N → k.Alone env cfg L₀ R W Q i) (disjoint : Disjoint N R W)
    {order : List Nat} {L : Launch Thread} (h : SeqRun (k.threads cfg) order L₀ L)
    (inN : ∀ i ∈ order, i < N) (covers : ∀ i, i < N → i ∈ order) :
    (∀ i, i < N → ∃ m, Q i m ∧ ∀ a, R i a ∨ W i a → L.mem a = m a) ∧
    (∀ a, (∀ i, i < N → ¬ W i a) → L.mem a = L₀.mem a) := by
  obtain ⟨P, hR, hW, hQ⟩ := k.solo wf ready alone disjoint
  obtain ⟨-, hmem, hframe⟩ := P.sequential h inN covers
  subst hR hW
  exact ⟨fun i hi => ⟨P.fmem i, hQ i hi, hmem i hi⟩, hframe⟩

/-- Launch geometry: in a grid whose width in threads fits in 32 bits,
    threads with the same block width and different (block, thread) x
    indices have different `tx`. -/
theorem Ptx.Config.tx_inj {c d : Config} (hn : c.ntidX = d.ntidX)
    (hc : c.tidX.toNat < c.ntidX.toNat) (hd : d.tidX.toNat < d.ntidX.toNat)
    (fc : c.ctaidX.toNat * c.ntidX.toNat + c.tidX.toNat < 2^32)
    (fd : d.ctaidX.toNat * d.ntidX.toNat + d.tidX.toNat < 2^32)
    (h : c.tx = d.tx) : c.ctaidX = d.ctaidX ∧ c.tidX = d.tidX := by
  have tn : ∀ e : Config, e.ctaidX.toNat * e.ntidX.toNat + e.tidX.toNat < 2^32 →
      e.tx.toNat = e.ctaidX.toNat * e.ntidX.toNat + e.tidX.toNat := by
    intro e fe
    have h1 : e.ctaidX.toNat * e.ntidX.toNat < 2^32 := by omega
    simp only [Config.tx, BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt fe]
  have key : ∀ (N a r : Nat), r < N → (a * N + r) % N = r ∧ (a * N + r) / N = a := by
    intro N a r hr
    have hN : 0 < N := by omega
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hN,
      Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]
    exact ⟨rfl, Nat.zero_add a⟩
  have e := congrArg BitVec.toNat h
  rw [tn c fc, tn d fd, hn] at e
  rw [hn] at hc
  have kc := key _ c.ctaidX.toNat _ hc
  have kd := key _ d.ctaidX.toNat _ hd
  rw [e] at kc
  exact ⟨BitVec.eq_of_toNat_eq (kc.2.symm.trans kd.2), BitVec.eq_of_toNat_eq (kc.1.symm.trans kd.1)⟩

end Kern
