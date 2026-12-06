import Proofs.Kern.Kernels.MulCols
import Proofs.Kern.Kernels.Carry

/-! `MulCols` then `Carry`: the generated PTX of the two kernels multiplies.

A launch of `MulCols` runs to completion from the memory of `M₀` to that of
`M`; then a launch of `Carry` runs to completion from that memory (`C₀`) to
`C`, with the `MulCols` output buffer as its column buffer. Both launches
are arbitrary complete interleavings. -/
namespace Kern.Mul
open Ptx Arith.Mul

section
variable {envM envC : BufEnv} {cfgM cfgC : Nat → Config} {NM NC : Nat}
  {M₀ M C₀ C : Launch Thread} {nx ny jobs : U32}

/-- **Product.** Under the contracts of both kernels, with the `MulCols`
    output apart from its inputs, threads of pairwise different coordinates
    covering the work in both launches, and `Carry` reading the columns
    where `MulCols` stored them (`hbase`) from the memory it left (`hmem`):
    for every job `j < jobs` the `nx+ny` cells `z[j*(nx+ny) ..]` of the
    `Carry` output decode to the product of the numbers that the `nx` cells
    `x[j*nx ..]` and the `ny` cells `y[j*ny ..]` held before the `MulCols`
    launch. `x` and `y` may overlap or coincide. -/
theorem product
    (readyM : Ast.MulCols.kernel.Ready envM cfgM NM M₀) (cM : MulCols.Contract envM nx ny jobs)
    (pM : MulCols.Params cfgM NM nx ny jobs)
    (zx : envM.Apart Ast.MulCols.z Ast.MulCols.x) (zy : envM.Apart Ast.MulCols.z Ast.MulCols.y)
    (dM : Distinct cfgM NM) (covM : MulCols.Covers cfgM NM nx ny jobs)
    {stepsM : Nat} (hM : LSteps (Ast.MulCols.kernel.threads cfgM) NM stepsM M₀ M)
    (doneM : ∀ i, i < NM → (M.thr i).halted = true)
    (readyC : Ast.Carry.kernel.Ready envC cfgC NC C₀) (cC : Carry.Contract envC nx ny jobs)
    (pC : Carry.Params cfgC NC nx ny jobs) (dC : Distinct cfgC NC)
    (covC : Carry.Covers cfgC NC jobs)
    (hbase : envC.base Ast.Carry.c = envM.base Ast.MulCols.z) (hmem : C₀.mem = M.mem)
    {stepsC : Nat} (hC : LSteps (Ast.Carry.kernel.threads cfgC) NC stepsC C₀ C)
    (doneC : ∀ i, i < NC → (C.thr i).halted = true) (j : Nat) (hj : j < jobs.toNat) :
    decode (cells (buf envC C.mem Ast.Carry.z) (j * (nx.toNat + ny.toNat))
        (nx.toNat + ny.toNat)) =
      decode (cells (buf envM M₀.mem Ast.MulCols.x) (j * nx.toNat) nx.toNat) *
        decode (cells (buf envM M₀.mem Ast.MulCols.y) (j * ny.toNat) ny.toNat) := by
  rw [← value_job (buf envM M₀.mem Ast.MulCols.x), ← value_job (buf envM M₀.mem Ast.MulCols.y)]
  refine Carry.launch_products readyC cC pC dC covC _ _ (fun j k hj hk => ?_) hC doneC j hj
  rw [hmem, buf_base hbase]
  exact MulCols.launch_columns readyM cM pM zx zy dM covM hM doneM j k hj hk

/-- **Squares.** One operand buffer passed twice (`y` has the base and the
    length of `x`) with `ny = nx`: the hypotheses of `product` are then
    those on `x` alone, and each job's `2*nx` output cells decode to the
    square of its operand. -/
theorem square
    (readyM : Ast.MulCols.kernel.Ready envM cfgM NM M₀) (cM : MulCols.Contract envM nx nx jobs)
    (pM : MulCols.Params cfgM NM nx nx jobs)
    (same : envM.base Ast.MulCols.y = envM.base Ast.MulCols.x ∧
      envM.len Ast.MulCols.y = envM.len Ast.MulCols.x)
    (zx : envM.Apart Ast.MulCols.z Ast.MulCols.x)
    (dM : Distinct cfgM NM) (covM : MulCols.Covers cfgM NM nx nx jobs)
    {stepsM : Nat} (hM : LSteps (Ast.MulCols.kernel.threads cfgM) NM stepsM M₀ M)
    (doneM : ∀ i, i < NM → (M.thr i).halted = true)
    (readyC : Ast.Carry.kernel.Ready envC cfgC NC C₀) (cC : Carry.Contract envC nx nx jobs)
    (pC : Carry.Params cfgC NC nx nx jobs) (dC : Distinct cfgC NC)
    (covC : Carry.Covers cfgC NC jobs)
    (hbase : envC.base Ast.Carry.c = envM.base Ast.MulCols.z) (hmem : C₀.mem = M.mem)
    {stepsC : Nat} (hC : LSteps (Ast.Carry.kernel.threads cfgC) NC stepsC C₀ C)
    (doneC : ∀ i, i < NC → (C.thr i).halted = true) (j : Nat) (hj : j < jobs.toNat) :
    decode (cells (buf envC C.mem Ast.Carry.z) (j * (nx.toNat + nx.toNat))
        (nx.toNat + nx.toNat)) =
      decode (cells (buf envM M₀.mem Ast.MulCols.x) (j * nx.toNat) nx.toNat) ^ 2 := by
  have zy : envM.Apart Ast.MulCols.z Ast.MulCols.y := by
    intro i k hi hk e
    rw [same.2] at hk
    exact zx i k hi hk (by rw [e, BufEnv.addr, BufEnv.addr, same.1])
  have h := product readyM cM pM zx zy dM covM hM doneM readyC cC pC dC covC hbase hmem hC doneC
    j hj
  rw [buf_base same.1] at h
  rw [Nat.pow_two]
  exact h

end

/-- Two one-limb jobs: one operand buffer of 2 cells at `0x1000` passed as
    `x` and as `y`, and `z` of 6 cells at `0x2000`. -/
private def squareEnv : BufEnv where
  base b := if b = 0 then 0x2000 else 0x1000
  len b := if b = 0 then 6 else 2

/-- The buffer hypotheses of `square` can be met. -/
example : MulCols.Contract squareEnv 1 1 2 ∧
    squareEnv.base Ast.MulCols.y = squareEnv.base Ast.MulCols.x ∧
    squareEnv.len Ast.MulCols.y = squareEnv.len Ast.MulCols.x ∧
    squareEnv.Apart Ast.MulCols.z Ast.MulCols.x := by
  have valid : squareEnv.Valid 3 :=
    ⟨fun b _ => by by_cases h : b = 0 <;> simp [squareEnv, h],
     fun b _ => by by_cases h : b = 0 <;> simp [squareEnv, h]⟩
  exact ⟨⟨valid, by decide, by decide, by decide, by decide, by decide⟩, rfl, rfl,
    .of_ranges valid (by decide) (by decide) (.inr (by decide))⟩

/-- **The compiler's output multiplies.** If the compiler accepts sources
    under the names `MulCols` and `Carry`, they are the Go spellings of two
    kernels whose PTX renderings are the two targets, and every complete
    interleaving of a launch of the first followed by every complete
    interleaving of a launch of the second, under the hypotheses of
    `product`, leaves in the output cells of each job the product of its
    operands. -/
theorem compiled_product {goM ptxM goC ptxC : ByteArray}
    (compM : compileKern "MulCols" goM = some ptxM)
    (compC : compileKern "Carry" goC = some ptxC) :
    ∃ kM kC : Kernel, goM = canonicalGo kM ∧ ptxM = canonicalPtx kM ∧
      goC = canonicalGo kC ∧ ptxC = canonicalPtx kC ∧
      ∀ {envM envC : BufEnv} {cfgM cfgC : Nat → Config} {NM NC : Nat}
        {M₀ M C₀ C : Launch Thread} {nx ny jobs : U32},
        kM.Ready envM cfgM NM M₀ → MulCols.Contract envM nx ny jobs →
        MulCols.Params cfgM NM nx ny jobs →
        envM.Apart Ast.MulCols.z Ast.MulCols.x → envM.Apart Ast.MulCols.z Ast.MulCols.y →
        Distinct cfgM NM → MulCols.Covers cfgM NM nx ny jobs →
        ∀ {stepsM : Nat}, LSteps (kM.threads cfgM) NM stepsM M₀ M →
        (∀ i, i < NM → (M.thr i).halted = true) →
        kC.Ready envC cfgC NC C₀ → Carry.Contract envC nx ny jobs →
        Carry.Params cfgC NC nx ny jobs → Distinct cfgC NC → Carry.Covers cfgC NC jobs →
        envC.base Ast.Carry.c = envM.base Ast.MulCols.z → C₀.mem = M.mem →
        ∀ {stepsC : Nat}, LSteps (kC.threads cfgC) NC stepsC C₀ C →
        (∀ i, i < NC → (C.thr i).halted = true) →
        ∀ j, j < jobs.toNat →
          decode (cells (buf envC C.mem Ast.Carry.z) (j * (nx.toNat + ny.toNat))
              (nx.toNat + ny.toNat)) =
            decode (cells (buf envM M₀.mem Ast.MulCols.x) (j * nx.toNat) nx.toNat) *
              decode (cells (buf envM M₀.mem Ast.MulCols.y) (j * ny.toNat) ny.toNat) :=
  ⟨Ast.MulCols.kernel, Ast.Carry.kernel, (MulCols.compiled compM).1, (MulCols.compiled compM).2,
    (Carry.compiled compC).1, (Carry.compiled compC).2,
    fun readyM cM pM zx zy dM covM _ hM doneM readyC cC pC dC covC hbase hmem _ hC doneC j hj =>
      product readyM cM pM zx zy dM covM hM doneM readyC cC pC dC covC hbase hmem hC doneC j hj⟩

end Kern.Mul
