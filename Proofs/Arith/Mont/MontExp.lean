import Proofs.Arith.Mont.Ladder

/-! The exponentiation of `src/math/big/_gen/kernels/montexp.go`: conversion
to Montgomery form, the left-to-right binary loop over all `32e` exponent
bits, and the conversion out, over an abstract multiply step with the
endpoint property of the kernels' Montgomery multiplication.

Line numbers refer to `montexp.go`. `x`, `rr`, `y` are the record's base,
`R^2 mod m` and exponent limbs; the modulus and `mp` are inside the multiply
step. Slot `Z` is the kernel's `ONE`. -/
namespace Arith.Mont

/-- The loop state: the scratch and the scanner. -/
structure ExpSt where
  sl : Slots
  sc : Scan

/-- Lines 80-113 of iteration `k` (`act = 1` unless overwritten). -/
def expSel (y : Limbs) (last k : U32) (sc : Scan) : Sel :=
  if k < 2 then                                       -- if k < 2 { pb = yo
    if k = 0 then ⟨.X, .Y, .X, 1, sc⟩                  --   if k == 0 { pa = xo; pd = xo }
    else ⟨.Z, .Y, .A, 1, sc⟩                           --   else { pa = oo; pd = ao }
  else if k < last then                               -- else { pa = ao; pd = ao; if k < last {
    if k &&& 1 = 0 then                               --   par = k & 1; if par == 0 {
      ⟨.A, .A, .A, 1, scanStep y sc⟩                   --     next bit into top; pb = ao }
    else ⟨.A, .X, .A, sc.top, sc⟩                      --   else { pb = xo; act = top }
  else ⟨.A, .Z, .A, 1, sc⟩                             -- } else { pb = oo } }

/-- Lines 80-203: iteration `k` of the main loop. -/
def expStep (mm : MulFn) (y : Limbs) (last k : U32) (st : ExpSt) : ExpSt :=
  let sel := expSel y last k st.sc
  if sel.act ≠ 0 then                                 -- if act != 0
    ⟨mulStep mm sel.pa sel.pb sel.pd st.sl, sel.sc⟩   -- lines 115-202
  else ⟨st.sl, sel.sc⟩

/-- Lines 63-72: iteration `j0 = j` of the set-up loop. -/
def expInitStep (x rr : Limbs) (j : Nat) (sl : Slots) : Slots :=
  { sl with
    X := upd sl.X j (x j)                             -- s[xo+j0] = c[bo+j0]
    Y := upd sl.Y j (rr j)                            -- s[yo+j0] = c[ro+j0]
    Z := upd sl.Z j 0 }                               -- s[oo+j0] = 0

/-- Lines 62-211: the thread's whole computation. `sl0` is the scratch as
    found and `z` the output slot as found; the result is the output slot. -/
def montExp (mm : MulFn) (x rr y : Limbs) (n : Nat) (e : U32) (sl0 : Slots) (z : Limbs) : Limbs :=
  let sl := loop (expInitStep x rr) 0 n sl0           -- for j0 := zero; j0 < n; j0++
  let sl : Slots := { sl with Z := upd sl.Z 0 1 }     -- s[oo] = 1
  let ops : U32 := e * 64                             -- ops = e * 64
  let last : U32 := ops + 2                           -- last = ops + 2
  let ops : U32 := last + 1                           -- ops = last + 1
  let st : ExpSt := ⟨sl, ⟨e, 0, 0, 0⟩⟩                 -- wi = e; nb, ew, top start at 0
  let st := loop (fun k st => expStep mm y last (BitVec.ofNat 32 k) st) 0 ops.toNat st
  loop (fun j z => upd z j (st.sl.A j)) 0 n z         -- for j6: z[zo+j6] = s[ao+j6]

/-! ### The steps -/

theorem expStep_of_sel (mm : MulFn) {y : Limbs} {last k : U32} {st : ExpSt} {sel : Sel}
    (h : expSel y last k st.sc = sel) :
    expStep mm y last k st =
      if sel.act ≠ 0 then ⟨mulStep mm sel.pa sel.pb sel.pd st.sl, sel.sc⟩
      else ⟨st.sl, sel.sc⟩ := by
  subst h; rfl

theorem expStep_zero (mm : MulFn) (y : Limbs) (last : U32) (st : ExpSt) :
    expStep mm y last (BitVec.ofNat 32 0) st = ⟨mulStep mm .X .Y .X st.sl, st.sc⟩ := by
  have h : expSel y last (BitVec.ofNat 32 0) st.sc = ⟨.X, .Y, .X, 1, st.sc⟩ := by
    unfold expSel; rw [ite_eq_left (by decide), ite_eq_left (by decide)]
  rw [expStep_of_sel mm h]
  exact ite_eq_left (show (1 : U32) ≠ 0 by decide)

theorem expStep_one (mm : MulFn) (y : Limbs) (last : U32) (st : ExpSt) :
    expStep mm y last (BitVec.ofNat 32 1) st = ⟨mulStep mm .Z .Y .A st.sl, st.sc⟩ := by
  have h : expSel y last (BitVec.ofNat 32 1) st.sc = ⟨.Z, .Y, .A, 1, st.sc⟩ := by
    unfold expSel; rw [ite_eq_left (by decide), ite_eq_right (by decide)]
  rw [expStep_of_sel mm h]
  exact ite_eq_left (show (1 : U32) ≠ 0 by decide)

theorem expStep_even (mm : MulFn) (y : Limbs) (last : U32) (st : ExpSt) {k : Nat}
    (hk : k < 2^32) (h2 : 2 ≤ k) (hl : k < last.toNat) (hpar : k % 2 = 0) :
    expStep mm y last (BitVec.ofNat 32 k) st =
      ⟨mulStep mm .A .A .A st.sl, scanStep y st.sc⟩ := by
  have c1 : ¬ (BitVec.ofNat 32 k < (2 : U32)) := by
    rw [ofNat_lt_iff hk]; show ¬ k < 2; omega
  have c2 : BitVec.ofNat 32 k < last := (ofNat_lt_iff hk last).mpr hl
  have c3 : BitVec.ofNat 32 k &&& 1 = 0 :=
    BitVec.eq_of_toNat_eq (by rw [ofNat_and_one hk, hpar]; rfl)
  have h : expSel y last (BitVec.ofNat 32 k) st.sc = ⟨.A, .A, .A, 1, scanStep y st.sc⟩ := by
    unfold expSel; rw [ite_eq_right c1, ite_eq_left c2, ite_eq_left c3]
  rw [expStep_of_sel mm h]
  exact ite_eq_left (show (1 : U32) ≠ 0 by decide)

theorem expStep_odd (mm : MulFn) (y : Limbs) (last : U32) (st : ExpSt) {k : Nat}
    (hk : k < 2^32) (h2 : 2 ≤ k) (hl : k < last.toNat) (hpar : k % 2 = 1) :
    expStep mm y last (BitVec.ofNat 32 k) st =
      if st.sc.top ≠ 0 then ⟨mulStep mm .A .X .A st.sl, st.sc⟩ else ⟨st.sl, st.sc⟩ := by
  have c1 : ¬ (BitVec.ofNat 32 k < (2 : U32)) := by
    rw [ofNat_lt_iff hk]; show ¬ k < 2; omega
  have c2 : BitVec.ofNat 32 k < last := (ofNat_lt_iff hk last).mpr hl
  have c3 : ¬ (BitVec.ofNat 32 k &&& 1 = 0) := by
    intro h
    have := congrArg BitVec.toNat h
    rw [ofNat_and_one hk, hpar] at this
    exact absurd this (by decide)
  have h : expSel y last (BitVec.ofNat 32 k) st.sc = ⟨.A, .X, .A, st.sc.top, st.sc⟩ := by
    unfold expSel; rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right c3]
  rw [expStep_of_sel mm h]

theorem expStep_last (mm : MulFn) (y : Limbs) (last : U32) (st : ExpSt) {k : Nat}
    (hk : k < 2^32) (h2 : 2 ≤ k) (hl : k = last.toNat) :
    expStep mm y last (BitVec.ofNat 32 k) st = ⟨mulStep mm .A .Z .A st.sl, st.sc⟩ := by
  have c1 : ¬ (BitVec.ofNat 32 k < (2 : U32)) := by
    rw [ofNat_lt_iff hk]; show ¬ k < 2; omega
  have c2 : ¬ (BitVec.ofNat 32 k < last) := by rw [ofNat_lt_iff hk]; omega
  have h : expSel y last (BitVec.ofNat 32 k) st.sc = ⟨.A, .Z, .A, 1, st.sc⟩ := by
    unfold expSel; rw [ite_eq_right c1, ite_eq_right c2]
  rw [expStep_of_sel mm h]
  exact ite_eq_left (show (1 : U32) ≠ 0 by decide)

/-! ### Invariants -/

/-- The ladder invariant with exponent prefix `P`: `X` holds the Montgomery
    form of the base, `Z` the number 1 and `A` the Montgomery form of
    `x^P`. -/
structure ExpInv (M n xv : Nat) (sl : Slots) (P : Nat) : Prop where
  X : val sl.X n = xv * 2^(32*n) % M
  Z : val sl.Z n = 1
  A : val sl.A n = xv^P * 2^(32*n) % M

/-- One exponent bit (iterations `k` even and `k+1`): square, then multiply
    by the base if the bit is set. -/
theorem exp_pair {mm : MulFn} {M n : Nat} (hspec : MontSpec mm M n) (hodd : M % 2 = 1)
    (hM : M ≤ 2^(32*n)) {y : Limbs} {e : Nat} {last : U32} {k : Nat}
    (hk : k + 1 < 2^32) (h2 : 2 ≤ k) (hl : k + 1 < last.toNat) (hpar : k % 2 = 0)
    {xv P rem : Nat} {st : ExpSt} (hinv : ExpInv M n xv st.sl P)
    (hsc : ScanInv y st.sc (rem + 1)) (hrem : rem < 32 * e) :
    ExpInv M n xv
        (expStep mm y last (BitVec.ofNat 32 (k+1)) (expStep mm y last (BitVec.ofNat 32 k) st)).sl
        (2 * P + val y e / 2^rem % 2) ∧
      ScanInv y
        (expStep mm y last (BitVec.ofNat 32 (k+1)) (expStep mm y last (BitVec.ofNat 32 k) st)).sc
        rem := by
  obtain ⟨hscan, htop⟩ := scanStep_inv hsc hrem
  rw [expStep_even mm y last st (by omega) h2 (by omega) hpar,
    expStep_odd mm y last _ hk (by omega) hl (by omega)]
  have hA := ladder_pair hspec hodd hM htop (Nat.mod_lt _ (by decide)) hinv.X hinv.A
  show ExpInv M n xv (ite ((scanStep y st.sc).top ≠ 0) _ _ : ExpSt).sl _ ∧
    ScanInv y (ite ((scanStep y st.sc).top ≠ 0) _ _ : ExpSt).sc rem
  split
  · rename_i hne
    rw [ite_eq_left hne] at hA
    exact ⟨⟨hinv.X, hinv.Z, hA⟩, hscan⟩
  · rename_i hne
    rw [ite_eq_right hne] at hA
    exact ⟨⟨hinv.X, hinv.Z, hA⟩, hscan⟩

theorem expInit_loop (x rr : Limbs) (sl0 : Slots) (n : Nat) :
    ∀ j, j < n → (loop (expInitStep x rr) 0 n sl0).X j = x j ∧
      (loop (expInitStep x rr) 0 n sl0).Y j = rr j ∧
      (loop (expInitStep x rr) 0 n sl0).Z j = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [loop, Nat.zero_add]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · obtain ⟨h1, h2, h3⟩ := ih j hlt
      simp only [expInitStep]
      rw [upd_other _ _ _ _ (by omega), upd_other _ _ _ _ (by omega),
        upd_other _ _ _ _ (by omega)]
      exact ⟨h1, h2, h3⟩
    · simp only [expInitStep, upd_same]
      exact ⟨trivial, trivial, trivial⟩

/-- The bit pairs: after `t` exponent bits `A` is the Montgomery form of
    `x^(y / 2^(32e-t))`. -/
theorem exp_pairs {mm : MulFn} {M n : Nat} (hspec : MontSpec mm M n) (hodd : M % 2 = 1)
    (hM : M ≤ 2^(32*n)) {y : Limbs} {e : Nat} {last : U32}
    (he : 64 * e + 3 < 2^32) (hlast : last.toNat = 64 * e + 2)
    {xv : Nat} {st : ExpSt} (hinv : ExpInv M n xv st.sl 0) (hsc : ScanInv y st.sc (32 * e))
    (t : Nat) (ht : t ≤ 32 * e) :
    ExpInv M n xv (loop (fun k st => expStep mm y last (BitVec.ofNat 32 k) st) 2 (2 * t) st).sl
        (val y e / 2^(32 * e - t)) ∧
      ScanInv y (loop (fun k st => expStep mm y last (BitVec.ofNat 32 k) st) 2 (2 * t) st).sc
        (32 * e - t) := by
  induction t with
  | zero =>
    have h0 : val y e / 2^(32 * e - 0) = 0 := Nat.div_eq_of_lt (val_lt y e)
    rw [h0]
    exact ⟨hinv, hsc⟩
  | succ t ih =>
    obtain ⟨hI, hS⟩ := ih (by omega)
    have hb : 64 * e + 3 < 2^32 := he
    have e1 : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
    have e2 : 32 * e - t = (32 * e - (t + 1)) + 1 := by omega
    have e3 : 2 + (2 * t + 1) = 2 + 2 * t + 1 := by omega
    rw [e1, loop, loop, e3]
    rw [e2] at hS
    have hp := exp_pair hspec hodd hM (e := e) (last := last) (k := 2 + 2 * t)
      (by omega) (by omega) (by omega) (by omega) hI hS (by omega)
    rw [prefix_step (val y e) (32 * e - (t + 1)), ← e2]
    exact hp

/-! ### Endpoint -/

/-- **Endpoint of `montexp.go`** over an abstract multiply step. For an odd
    modulus `M < R = 2^(32n)`, a base `x < M`, the constant `R² mod M`, an
    exponent of `e` limbs with `64e+3 < 2^32`, the output slot holds
    `x^y mod M`. This includes `y = 0` (the result is `1 mod M`) and `M = 1`
    (the result is `0`). -/
theorem montExp_spec {mm : MulFn} {M n : Nat} (hspec : MontSpec mm M n) (hodd : M % 2 = 1)
    (hM : M < 2^(32*n)) (x rr y : Limbs) (e : U32) (he : 64 * e.toNat + 3 < 2^32)
    (hx : val x n < M) (hrr : val rr n = 2^(32*n) * 2^(32*n) % M) (sl0 : Slots) (z : Limbs) :
    val (montExp mm x rr y n e sl0 z) n = val x n ^ val y e.toNat % M := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hM; omega
    · exact h
  have hMle : M ≤ 2^(32*n) := Nat.le_of_lt hM
  -- set-up
  have hinit := expInit_loop x rr sl0 n
  generalize hsl : loop (expInitStep x rr) 0 n sl0 = sl at hinit
  have hX : val sl.X n = val x n := val_congr (fun j hj => (hinit j hj).1)
  have hY : val sl.Y n = val rr n := val_congr (fun j hj => (hinit j hj).2.1)
  have hZ : val (upd sl.Z 0 1) n = 1 :=
    val_one hn (upd_same _ _ _) (fun j hj hjn => by
      rw [upd_other _ _ _ _ (by omega)]; exact (hinit j hjn).2.2)
  -- loop bounds
  have hlast : (e * 64 + 2 : U32).toNat = 64 * e.toNat + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul]
    show (e.toNat * 64 % 2^32 + 2) % 2^32 = _
    omega
  have hops : (e * 64 + 2 + 1 : U32).toNat = 2 + (2 * (32 * e.toNat) + 1) := by
    rw [BitVec.toNat_add, hlast]
    show (64 * e.toNat + 2 + 1) % 2^32 = _
    omega
  -- the result is slot A after the loop
  simp only [montExp, hsl]
  rw [val_congr (copy_loop _ z n), hops, loop_add]
  generalize hbody : (fun k st => expStep mm y (e * 64 + 2) (BitVec.ofNat 32 k) st) = body
  -- iterations 0 and 1
  have h01 : loop body 0 2 ⟨{ sl with Z := upd sl.Z 0 1 }, ⟨e, 0, 0, 0⟩⟩ =
      ⟨mulStep mm .Z .Y .A (mulStep mm .X .Y .X { sl with Z := upd sl.Z 0 1 }), ⟨e, 0, 0, 0⟩⟩ := by
    subst hbody
    show expStep mm y _ (BitVec.ofNat 32 1) (expStep mm y _ (BitVec.ofNat 32 0) _) = _
    rw [expStep_zero, expStep_one]
    rfl
  rw [h01]
  have hX1 : val (mulStep mm .X .Y .X { sl with Z := upd sl.Z 0 1 }).X n =
      val x n * 2^(32*n) % M := by
    have := hspec.toMont hodd hMle (a := sl.X) (b := sl.Y) (s := sl.T) (d := sl.X)
      (by rw [hX]; exact hx) (by rw [hY]; exact hrr)
    rw [hX] at this
    exact this
  have hA1 : val (mulStep mm .Z .Y .A (mulStep mm .X .Y .X { sl with Z := upd sl.Z 0 1 })).A n =
      1 * 2^(32*n) % M :=
    hspec.oneMont hodd (a := upd sl.Z 0 1) (b := sl.Y)
      (s := (mulStep mm .X .Y .X { sl with Z := upd sl.Z 0 1 }).T) (d := sl.A) hZ
      (by rw [hY]; exact hrr)
  have hinv0 : ExpInv M n (val x n)
      (mulStep mm .Z .Y .A (mulStep mm .X .Y .X { sl with Z := upd sl.Z 0 1 })) 0 :=
    ⟨hX1, hZ, by rw [Nat.pow_zero]; exact hA1⟩
  have hsc0 : ScanInv y (⟨e, 0, 0, 0⟩ : Scan) (32 * e.toNat) := by
    refine ⟨?_, ?_, ?_⟩
    · show (0 : U32).toNat < 32; decide
    · show 32 * e.toNat + 0 = _; omega
    · intro h; exact absurd h (show ¬ 0 < (0 : U32).toNat by decide)
  -- the bit pairs and the last iteration
  generalize hst2 : (⟨mulStep mm .Z .Y .A (mulStep mm .X .Y .X { sl with Z := upd sl.Z 0 1 }),
    ⟨e, 0, 0, 0⟩⟩ : ExpSt) = st2
  have hinv2 : ExpInv M n (val x n) st2.sl 0 := by subst hst2; exact hinv0
  have hsc2 : ScanInv y st2.sc (32 * e.toNat) := by subst hst2; exact hsc0
  have hpairs := exp_pairs hspec hodd hMle he hlast hinv2 hsc2 (32 * e.toNat) (Nat.le_refl _)
  rw [hbody] at hpairs
  rw [loop]
  show val (body (2 + 2 * (32 * e.toNat)) (loop body 2 (2 * (32 * e.toNat)) st2)).sl.A n = _
  generalize loop body 2 (2 * (32 * e.toNat)) st2 = st3 at hpairs
  obtain ⟨hI, _⟩ := hpairs
  subst hbody
  show val (expStep mm y (e * 64 + 2) (BitVec.ofNat 32 (2 + 2 * (32 * e.toNat))) st3).sl.A n = _
  rw [expStep_last mm y _ st3 (by omega) (by omega) (by rw [hlast]; omega)]
  have hfin := hspec.fromMont hodd hMle (a := st3.sl.A) (b := st3.sl.Z) (s := st3.sl.T)
    (d := st3.sl.A) hI.A hI.Z
  rw [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hfin
  exact hfin

/-- **Endpoint of `montexp.go`** with the kernel's own multiply step
    (`montMulCore`), under the kernel's contract. -/
theorem montExp_kernel (m x rr y : Limbs) (mp : U32) (n : Nat) (e : U32) (sl0 : Slots)
    (z : Limbs)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (he : 64 * e.toNat + 3 < 2^32)
    (hx : val x n < val m n)
    (hrr : val rr n = 2^(32*n) * 2^(32*n) % val m n) :
    val (montExp (fun a b s d => montMulCore a b m mp n s d) x rr y n e sl0 z) n =
      val x n ^ val y e.toNat % val m n :=
  montExp_spec (montMulCore_montSpec m mp n hinv) (inv_odd hinv) (val_lt m n) x rr y e he hx hrr
    sl0 z

end Arith.Mont
