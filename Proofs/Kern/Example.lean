import Proofs.Kern.Parallel
import Proofs.Kern.Ast.VecAdd

/-! A worked example of the proof pipeline, on the kernel

    func VecAdd(tx, ty uint32, z, x, y []uint32, n uint32)

whose thread `(tx, 0)` with `tx < n` stores `x[tx] + y[tx]` to `z[tx]`.

1. `VecAdd.body_triple` is a statement about the Go-subset body alone: its
   result and its footprint, by the rules of `Logic.lean`.
2. `VecAdd.launch` transports it to the generated PTX under every
   interleaving of a launch, through `Kernel.launch` (semantic
   preservation and non-interference).

Arithmetic theorems for the other kernels follow the same two steps. -/
namespace Kern.VecAdd
open Ptx Ast.VecAdd

/-- The thread has work to do. -/
abbrev Active (tx ty n : U32) : Prop := ty = 0 ∧ tx.toNat < n.toNat

/-- Cells the thread loads: `x[tx]` and `y[tx]`. -/
def Reads (env : BufEnv) (tx ty n : U32) (a : Addr) : Prop :=
  Active tx ty n ∧ (a = env.addr «x» tx ∨ a = env.addr «y» tx)

/-- Cells the thread stores: `z[tx]`. -/
def Writes (env : BufEnv) (tx ty n : U32) (a : Addr) : Prop :=
  Active tx ty n ∧ a = env.addr «z» tx

/-- The memory the thread leaves when it runs alone from `m`. -/
def result (env : BufEnv) (tx ty n : U32) (m : Memory) : Memory :=
  if Active tx ty n then
    update m (env.addr «z» tx) (m (env.addr «x» tx) + m (env.addr «y» tx))
  else m

theorem result_active {env : BufEnv} {tx ty n : U32} {m : Memory} (h : Active tx ty n) :
    result env tx ty n m =
      update m (env.addr «z» tx) (m (env.addr «x» tx) + m (env.addr «y» tx)) := by
  unfold result; split
  · rfl
  · contradiction

theorem result_idle {env : BufEnv} {tx ty n : U32} {m : Memory} (h : ¬ Active tx ty n) :
    result env tx ty n m = m := by
  unfold result; split
  · contradiction
  · rfl

/-- What the body keeps true of its inputs. -/
private def Inv (cx cy cn : U32) (m : Memory) (σ : State) : Prop :=
  σ.v32 «tx» = cx ∧ σ.v32 «ty» = cy ∧ σ.v32 «n» = cn ∧ σ.mem = m

/-- **Source level.** With all three buffers at least `n` long, the body
    run with coordinates `tx`, `ty` and parameter `n` terminates without a
    bounds fault inside `Reads`/`Writes` and leaves `result`. -/
theorem body_triple (env : BufEnv) (cx cy cn : U32) (m : Memory)
    (hlen : ∀ b, b < 3 → cn.toNat ≤ env.len b) :
    Triple env (Reads env cx cy cn) (Writes env cx cy cn)
      (fun σ => σ.v32 «tx» = cx ∧ σ.v32 «ty» = cy ∧ σ.v32 «n» = cn ∧ σ.mem = m) body
      (fun σ => σ.mem = result env cx cy cn m) := by
  have decl : ∀ v, 3 ≤ v → Triple env (Reads env cx cy cn) (Writes env cx cy cn)
      (Inv cx cy cn m) (.decl .w32 v 0) (Inv cx cy cn m) := by
    intro v hv
    refine .pre (fun σ ⟨h0, h1, h2, hm⟩ => ?_) (Triple.decl (Q := Inv cx cy cn m))
    refine ⟨?_, ?_, ?_, hm⟩ <;> simp only [State.set32_v32] <;>
      rw [update_other _ _ _ _ (by simp only [«tx», «ty», «n»]; omega)] <;> assumption
  refine .seq (decl «a» (by decide)) (.seq (decl «b» (by decide)) (.ifThen (.ifThen
      (.pre ?_ (.seq .load (.seq .load (.seq .bin .store)))) ?_) ?_))
  · -- the thread is active: two loads, an add and a store
    intro σ ⟨⟨⟨h0, h1, h2, hm⟩, c1⟩, c2⟩
    have hty : cy = 0 := by simpa [Cmp.eval, h1] using c1
    have htx : cx.toNat < cn.toNat := by simpa [Cmp.eval, h0, h2] using c2
    have act : Active cx cy cn := ⟨hty, htx⟩
    have hz : cn.toNat ≤ env.len «z» := hlen 0 (by decide)
    have hx : cn.toNat ≤ env.len «x» := hlen 1 (by decide)
    have hy : cn.toNat ≤ env.len «y» := hlen 2 (by decide)
    simp only [Opd.eval_var32, State.set32_v32, State.set_mem, update_same, h0, BinOp.eval,
      update_other _ 3 0 _ (by decide), update_other _ 4 0 _ (by decide),
      update_other _ 4 3 _ (by decide), result_active act]
    exact ⟨by omega, ⟨act, .inl rfl⟩, by omega, ⟨act, .inr rfl⟩, by omega, ⟨act, rfl⟩,
      by rw [hm]⟩
  · -- `tx` is outside the vector
    intro σ ⟨⟨h0, h1, h2, hm⟩, _⟩ c2
    have htx : ¬ cx.toNat < cn.toNat := by simpa [Cmp.eval, h0, h2] using c2
    show σ.mem = result env cx cy cn m
    rw [result_idle (fun act => htx act.2), hm]
  · -- `ty` is not row 0
    intro σ ⟨h0, h1, h2, hm⟩ c1
    have hty : ¬ cy = 0 := by simpa [Cmp.eval, h1] using c1
    show σ.mem = result env cx cy cn m
    rw [result_idle (fun act => hty act.1), hm]

/-- **Launch level.** In a launch of the generated PTX with valid buffers
    of length at least `n`, `z` overlapping neither `x` nor `y`, and
    threads with pairwise different coordinates, every complete
    interleaving leaves `x[tx] + y[tx]` (from the initial memory) in
    `z[tx]` for every thread in row 0 with `tx < n`, and changes no other
    cell. -/
theorem launch {env : BufEnv} {cfg : Nat → Config} {N : Nat} {L₀ : Launch Thread}
    (ready : kernel.Ready env cfg N L₀) (valid : env.Valid 3) (n : U32)
    (hn : ∀ i, i < N → (cfg i).param32 3 = n)
    (hlen : ∀ b, b < 3 → n.toNat ≤ env.len b)
    (apart : ∀ i j : U32, i.toNat < n.toNat → j.toNat < n.toNat →
      env.addr «z» i ≠ env.addr «x» j ∧ env.addr «z» i ≠ env.addr «y» j)
    (distinct : ∀ i j, i < N → j < N → i ≠ j →
      ¬ ((cfg i).tx = (cfg j).tx ∧ (cfg i).ty = (cfg j).ty))
    {steps : Nat} {L : Launch Thread} (h : LSteps (kernel.threads cfg) N steps L₀ L)
    (done : ∀ i, i < N → (L.thr i).halted = true) :
    (∀ i, i < N → (cfg i).ty = 0 → (cfg i).tx.toNat < n.toNat →
      L.mem (env.addr «z» (cfg i).tx) =
        L₀.mem (env.addr «x» (cfg i).tx) + L₀.mem (env.addr «y» (cfg i).tx)) ∧
    (∀ a, (∀ i, i < N → ¬ Writes env (cfg i).tx (cfg i).ty n a) → L.mem a = L₀.mem a) := by
  have alone : ∀ i, i < N → kernel.Alone env cfg L₀
      (fun i => Reads env (cfg i).tx (cfg i).ty n) (fun i => Writes env (cfg i).tx (cfg i).ty n)
      (fun i m => m = result env (cfg i).tx (cfg i).ty n L₀.mem) i := by
    intro i hi
    refine Kernel.Alone.of_triple (R := fun i => Reads env (cfg i).tx (cfg i).ty n)
      (W := fun i => Writes env (cfg i).tx (cfg i).ty n)
      (Q := fun i m => m = result env (cfg i).tx (cfg i).ty n L₀.mem)
      (body_triple env (cfg i).tx (cfg i).ty n L₀.mem hlen) ⟨rfl, rfl, ?_, rfl⟩
    exact hn i hi
  have disjoint : Disjoint N (fun i => Reads env (cfg i).tx (cfg i).ty n)
      (fun i => Writes env (cfg i).tx (cfg i).ty n) := by
    intro i j hi hj hij a ⟨acti, ha⟩
    refine ⟨fun ⟨actj, hr⟩ => ?_, fun ⟨actj, hw⟩ => ?_⟩
    · have := apart (cfg i).tx (cfg j).tx acti.2 actj.2
      rcases hr with hr | hr
      · exact this.1 (ha.symm.trans hr)
      · exact this.2 (ha.symm.trans hr)
    · have hz := hlen 0 (by decide)
      have e := env.addr_inj valid (b := 0) (by decide) (i := (cfg i).tx) (j := (cfg j).tx)
        (by have := acti.2; omega) (by have := actj.2; omega) (ha.symm.trans hw)
      exact distinct i j hi hj hij ⟨e, acti.1.trans actj.1.symm⟩
  obtain ⟨_, hl⟩ := kernel.launch (by decide) ready alone disjoint
  obtain ⟨hres, hframe⟩ := (hl h).2.2 done
  refine ⟨fun i hi hty htx => ?_, hframe⟩
  obtain ⟨m, hm, hagree⟩ := hres i hi
  have act : Active (cfg i).tx (cfg i).ty n := ⟨hty, htx⟩
  rw [hagree _ (.inr ⟨act, rfl⟩), hm, result_active act, update_same]

end Kern.VecAdd
