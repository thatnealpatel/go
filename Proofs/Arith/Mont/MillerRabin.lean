import Proofs.Arith.Mont.Ladder

/-! The Miller-Rabin round of `src/math/big/_gen/kernels/millerrabin.go`,
over an abstract multiply step with the endpoint property of the kernels'
Montgomery multiplication, and its agreement with one round of
`nat.probablyPrimeMillerRabin` (`src/math/big/prime.go`).

Line numbers refer to `millerrabin.go`. `x` is the base, `m`, `rr`, `f`, `q`
are the candidate record's `N`, `R^2 mod N`, `R mod N` and `q` limbs, `kk`
its `k`. Slot `Z` is the kernel's `NM1`. No primality claim is made. -/
namespace Arith.Mont

/-- The loop state: the scratch, the scanner and `st` (0 running, 1 accepted,
    2 rejected). -/
structure MrSt where
  sl : Slots
  sc : Scan
  st : U32

/-- Lines 76-97: iteration `j0 = j` of the set-up loop, on the pair
    (scratch, `br`): copy the base, `R^2 mod N` and `R mod N`, and subtract
    `R mod N` from `N` into `NM1`. -/
def mrInitStep (x rr f m : Limbs) (j : Nat) (s : Slots × U64) : Slots × U64 :=
  let w : U32 := f j                                  -- w = c[fo+j0]
  let t : U64 := w.setWidth 64                        -- t = uint64(w)
  let pr : U64 := (m j).setWidth 64                   -- w = c[mo+j0]; pr = uint64(w)
  let pr : U64 := pr - t                              -- pr = pr - t
  let pr : U64 := pr - s.2                            -- pr = pr - br
  ({ s.1 with
     X := upd s.1.X j (x j)                           -- s[xo+j0] = p[po+j0]
     Y := upd s.1.Y j (rr j)                          -- s[yo+j0] = c[ro+j0]
     A := upd s.1.A j w                               -- s[ao+j0] = c[fo+j0]
     Z := upd s.1.Z j (pr.setWidth 32) },             -- s[no+j0] = uint32(pr)
   pr >>> (63 : Nat))                                 -- br = pr >> 63

/-- Lines 105-131 of iteration `o` (`act = 1`, `pa = pb = pd = ao` unless
    overwritten). -/
def mrSel (q : Limbs) (bend o : U32) (sc : Scan) : Sel :=
  if o = 0 then ⟨.X, .Y, .X, 1, sc⟩                    -- if o == 0 { pa = xo; pb = yo; pd = xo }
  else if o < bend then                               -- else if o < bend {
    if o &&& 1 = 1 then                               --   par = o & 1; if par == 1 {
      ⟨.A, .A, .A, 1, scanStep q sc⟩                   --     next bit into top }
    else ⟨.A, .X, .A, sc.top, sc⟩                      --   else { pb = xo; act = top } }
  else ⟨.A, .A, .A, 1, sc⟩

/-- Lines 226-237: iteration `j6 = j` of the comparison loop, on the pair
    (`e1`, `e2`). -/
def cmpStep (a f nm1 : Limbs) (j : Nat) (e : U32 × U32) : U32 × U32 :=
  let w : U32 := a j                                  -- w = s[ao+j6]
  let u : U32 := f j                                  -- u = c[fo+j6]
  let e1 : U32 := if w ≠ u then 0 else e.1            -- if w != u { e1 = 0 }
  let u : U32 := nm1 j                                -- u = s[no+j6]
  let e2 : U32 := if w ≠ u then 0 else e.2            -- if w != u { e2 = 0 }
  (e1, e2)

/-- Lines 222-254: the update of `st` after the multiply of iteration `o`. -/
def mrVerdict (f : Limbs) (n : Nat) (bm1 o : U32) (sl : Slots) (st : U32) : U32 :=
  if bm1 ≤ o then                                     -- if o >= bm1
    let e := loop (cmpStep sl.A f sl.Z) 0 n (1, 1)    -- e1 = 1; e2 = 1; for j6 := zero; ...
    if o = bm1 then                                   -- if o == bm1
      let st : U32 := if e.1 = 1 then 1 else st       --   if e1 == 1 { st = 1 }
      if e.2 = 1 then 1 else st                       --   if e2 == 1 { st = 1 }
    else
      let st : U32 := if e.1 = 1 then 2 else st       --   if e1 == 1 { st = 2 }
      if e.2 = 1 then 1 else st                       --   if e2 == 1 { st = 1 }
  else st

/-- Lines 104-255: iteration `o` of the main loop. -/
def mrStep (mm : MulFn) (q f : Limbs) (n : Nat) (bm1 bend o : U32) (s : MrSt) : MrSt :=
  if s.st = 0 then                                    -- if st == 0
    let sel := mrSel q bend o s.sc
    let sl := if sel.act ≠ 0 then                     -- if act != 0
        mulStep mm sel.pa sel.pb sel.pd s.sl          -- lines 133-220
      else s.sl
    ⟨sl, sel.sc, mrVerdict f n bm1 o sl s.st⟩
  else s

/-- Lines 74-261: the thread's whole computation; the result is the word
    stored in `v[tx]`. `sl0` is the scratch as found. The kernel's `n` is
    the u32 `BitVec.ofNat 32 n`. -/
def millerRabin (mm : MulFn) (x rr f q m : Limbs) (kk : U32) (n : Nat) (sl0 : Slots) : U32 :=
  let r := loop (mrInitStep x rr f m) 0 n (sl0, 0)    -- br = 0; for j0 := zero; j0 < n; j0++
  let bm1 : U32 := BitVec.ofNat 32 n * 64             -- bm1 = n * 64
  let bend : U32 := bm1 + 1                           -- bend = bm1 + 1
  let ops : U32 := bm1 + kk                           -- ops = bm1 + kk
  let s : MrSt := ⟨r.1, ⟨BitVec.ofNat 32 n, 0, 0, 0⟩, 0⟩  -- wi = n; nb, ew, top, st start at 0
  let s := loop (fun o s => mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s) 0 ops.toNat s
  if s.st = 1 then 1 else 0                           -- if st == 1 { v[tx] = 1 } else { v[tx] = 0 }

/-! ### The scalar round

Two transcriptions on natural numbers, with `nm1 = N - 1` and `q`, `k` as
given. `mrRound` is the kernel's test oracle `mrRound`
(`_gen/kernels/millerrabin_test.go` lines 51-70), which is the loop body
`nat.probablyPrimeMillerRabin` had before its rounds moved to
`(*millerRabin).round`: it tests `y == nm1` before `y == 1`. `scalarRound`
is `(*millerRabin).round` (`prime.go` lines 153-166), which tests `y == 1`
first. They agree for `N ≥ 3` (`scalarRound_eq`). -/

/-- The loop of the oracle (`millerrabin_test.go` lines 60-69) with `cnt`
    iterations left. -/
def mrLoop (N : Nat) : Nat → Nat → Bool
  | 0, _ => false                                     -- loop over: return false
  | cnt+1, y =>
    let y := y * y % N                                -- y.Mul(y, y).Mod(y, n)
    if y = N - 1 then true                            -- if y.Cmp(nm1) == 0 { return true }
    else if y = 1 then false                          -- if y.Cmp(one) == 0 { return false }
    else mrLoop N cnt y

/-- The oracle `mrRound` (`millerrabin_test.go` lines 56-69) for the base
    `x`: whether the candidate passes this round. -/
def mrRound (N x q k : Nat) : Bool :=
  let y := x^q % N                                    -- y := Exp(x, q, n)
  if y = 1 ∨ y = N - 1 then true                      -- if y == 1 || y == nm1 { return true }
  else mrLoop N (k - 1) y                             -- for j := uint(1); j < k; j++

/-- The loop of `(*millerRabin).round` (`prime.go` lines 156-163), entered
    with `pass = false` and `cnt` values of `j` left; the result is `pass`
    at the return. -/
def scalarLoop (N : Nat) : Nat → Nat → Bool
  | 0, _ => false                                     -- j < mr.k fails: return pass
  | cnt+1, y =>
    let y := y * y % N                                -- y = y.sqr(y); mr.quo, y = div(y, mr.n)
    if y = 1 then false                               -- if y.cmp(natOne) == 0 { break }
    else if y = N - 1 then true                       -- pass = y.cmp(mr.nm1) == 0; !pass fails
    else scalarLoop N cnt y                           -- pass is false: next j

/-- `(*millerRabin).round` (`prime.go` lines 153-166) for the base `x`. -/
def scalarRound (N x q k : Nat) : Bool :=
  let y := x^q % N                                    -- y := expNN(x, mr.q, mr.n)
  if y = 1 ∨ y = N - 1 then true                      -- pass := y == 1 || y == nm1: no loop
  else scalarLoop N (k - 1) y                         -- for j := uint(1); j < mr.k && !pass; j++

theorem scalarLoop_eq {N : Nat} (h3 : 3 ≤ N) (cnt : Nat) :
    ∀ y, scalarLoop N cnt y = mrLoop N cnt y := by
  induction cnt with
  | zero => intro y; rfl
  | succ cnt ih =>
    intro y
    show (if y * y % N = 1 then false else if y * y % N = N - 1 then true
        else scalarLoop N cnt (y * y % N)) =
      (if y * y % N = N - 1 then true else if y * y % N = 1 then false
        else mrLoop N cnt (y * y % N))
    by_cases a1 : y * y % N = 1
    · have a2 : ¬ y * y % N = N - 1 := by omega
      rw [ite_eq_left a1, ite_eq_right a2, ite_eq_left a1]
    · rw [ite_eq_right a1]
      by_cases a2 : y * y % N = N - 1
      · rw [ite_eq_left a2, ite_eq_left a2]
      · rw [ite_eq_right a2, ite_eq_right a2, ite_eq_right a1, ih]

/-- For `N ≥ 3` the round of `prime.go` and the kernel's oracle agree. -/
theorem scalarRound_eq {N : Nat} (h3 : 3 ≤ N) (x q k : Nat) :
    scalarRound N x q k = mrRound N x q k := by
  show (if x^q % N = 1 ∨ x^q % N = N - 1 then true else scalarLoop N (k - 1) (x^q % N)) =
    (if x^q % N = 1 ∨ x^q % N = N - 1 then true else mrLoop N (k - 1) (x^q % N))
  rw [scalarLoop_eq h3]

/-! ### Set-up -/

/-- State of the set-up loop before iteration `cnt`. -/
structure MrInitInv (x rr f m : Limbs) (cnt : Nat) (s : Slots × U64) : Prop where
  X : ∀ j, j < cnt → s.1.X j = x j
  Y : ∀ j, j < cnt → s.1.Y j = rr j
  A : ∀ j, j < cnt → s.1.A j = f j
  Z : val s.1.Z cnt + val f cnt = val m cnt + 2^(32*cnt) * s.2.toNat
  br : s.2.toNat ≤ 1

theorem mrInitStep_inv {x rr f m : Limbs} {cnt : Nat} {s : Slots × U64}
    (h : MrInitInv x rr f m cnt s) : MrInitInv x rr f m (cnt+1) (mrInitStep x rr f m cnt s) := by
  obtain ⟨hw, hlt⟩ := sub_word (m cnt) (f cnt) s.2 h.br
  have ext : ∀ (g : Limbs) (o : Limbs) (v : U32), (∀ j, j < cnt → o j = g j) → v = g cnt →
      ∀ j, j < cnt + 1 → upd o cnt v j = g j := by
    intro g o v ho hv j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [upd_other _ _ _ _ (by omega)]; exact ho j hlt
    · rw [upd_same]; exact hv
  refine ⟨ext x _ _ h.X rfl, ext rr _ _ h.Y rfl, ext f _ _ h.A rfl, ?_, hlt⟩
  have hZ := h.Z
  show val (upd s.1.Z cnt (((m cnt).setWidth 64 - (f cnt).setWidth 64 - s.2).setWidth 32))
      (cnt+1) + val f (cnt+1) = val m (cnt+1) + 2^(32*(cnt+1)) *
      (((m cnt).setWidth 64 - (f cnt).setWidth 64 - s.2) >>> (63 : Nat)).toNat
  rw [val_succ, val_succ f, val_succ m, upd_same, val_upd_ge _ _ (Nat.le_refl cnt), pow32_succ]
  generalize (((m cnt).setWidth 64 - (f cnt).setWidth 64 - s.2).setWidth 32 : U32).toNat = lo
    at hw ⊢
  generalize (((m cnt).setWidth 64 - (f cnt).setWidth 64 - s.2) >>> (63 : Nat)).toNat = br'
    at hw ⊢
  grind

theorem mrInit_loop (x rr f m : Limbs) (sl0 : Slots) (cnt : Nat) :
    MrInitInv x rr f m cnt (loop (mrInitStep x rr f m) 0 cnt (sl0, 0)) := by
  induction cnt with
  | zero =>
    exact ⟨fun j hj => by omega, fun j hj => by omega, fun j hj => by omega,
      by simp [loop, val], by simp [loop]⟩
  | succ cnt ih =>
    rw [loop, Nat.zero_add]
    exact mrInitStep_inv ih

/-- After the set-up loop `NM1 = N - (R mod N)` when `R mod N < N`: the
    subtraction does not borrow. -/
theorem mrInit_nm1 {x rr f m : Limbs} {n : Nat} {s : Slots × U64}
    (h : MrInitInv x rr f m n s) (hf : val f n < val m n) : val s.1.Z n = val m n - val f n := by
  have hZ := h.Z
  have hz := val_lt s.1.Z n
  have hm := val_lt m n
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h.br with h0 | h1
  · rw [h0] at hZ; omega
  · rw [h1] at hZ; omega

/-! ### Montgomery forms modulo an odd `N ≥ 3` -/

theorem pow2_mod_ne_zero {N : Nat} (hodd : N % 2 = 1) (h3 : 3 ≤ N) (k : Nat) : 2^k % N ≠ 0 := by
  intro h
  have hi := pow2_mul_invPow2 hodd k
  rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < N)] at hi
  omega

/-- The Montgomery form is injective on reduced numbers. -/
theorem mont_eq_iff {N : Nat} (hodd : N % 2 = 1) (n : Nat) {u v : Nat} (hu : u < N) (hv : v < N) :
    u * 2^(32*n) % N = v * 2^(32*n) % N ↔ u = v := by
  constructor
  · intro h
    have := mod_cancel (pow2_mul_invPow2 hodd (32*n)) h
    rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this
  · intro h; rw [h]

/-- `N - (R mod N)` is the Montgomery form of `N-1`. -/
theorem mont_neg_one {N R : Nat} (h3 : 3 ≤ N) (hF : R % N ≠ 0) :
    (N - 1) * R % N = N - R % N := by
  have hlt : R % N < N := Nat.mod_lt _ (by omega)
  have ha : (N - 1) * R % N < N := Nat.mod_lt _ (by omega)
  have hsum : ((N - 1) * R % N + R % N) % N = 0 := by
    rw [← Nat.add_mod]
    have e : (N - 1) * R + R = N * R := by
      have : N = (N - 1) + 1 := by omega
      rw [this, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    rw [e, Nat.mul_mod_right]
  generalize (N - 1) * R % N = a at ha hsum ⊢
  generalize R % N = F at hlt hF hsum ⊢
  by_cases hc : a + F < N
  · rw [Nat.mod_eq_of_lt hc] at hsum; omega
  · have e : (a + F) % N = a + F - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-! ### Comparisons -/

theorem cmp_loop (a f z : Limbs) (n : Nat) :
    ((loop (cmpStep a f z) 0 n (1, 1)).1 = 1 ↔ ∀ j, j < n → a j = f j) ∧
    ((loop (cmpStep a f z) 0 n (1, 1)).2 = 1 ↔ ∀ j, j < n → a j = z j) := by
  have step : ∀ (g : Limbs) (n : Nat) (e : U32), (e = 1 ↔ ∀ j, j < n → a j = g j) →
      ((if a n ≠ g n then 0 else e) = 1 ↔ ∀ j, j < n + 1 → a j = g j) := by
    intro g n e ih
    by_cases h : a n = g n
    · rw [ite_eq_right (Classical.not_not.mpr h)]
      constructor
      · intro h1 j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact ih.mp h1 j hlt
        · exact h
      · intro hall
        exact ih.mpr (fun j hj => hall j (Nat.lt_succ_of_lt hj))
    · rw [ite_eq_left h]
      constructor
      · intro h0; exact absurd h0 (by decide)
      · intro hall; exact absurd (hall n (Nat.lt_succ_self n)) h
  induction n with
  | zero =>
    exact ⟨⟨fun _ j hj => by omega, fun _ => rfl⟩, ⟨fun _ j hj => by omega, fun _ => rfl⟩⟩
  | succ n ih =>
    rw [loop, Nat.zero_add]
    exact ⟨step f n _ ih.1, step z n _ ih.2⟩

/-- Before the comparison iteration nothing is compared. -/
theorem mrVerdict_lt (f : Limbs) (n : Nat) {bm1 o : U32} (sl : Slots) (st : U32)
    (h : ¬ bm1 ≤ o) : mrVerdict f n bm1 o sl st = st := by
  unfold mrVerdict; rw [ite_eq_right h]

/-- Iteration `o = bm1`: accept when `A` equals `R mod N` or `NM1`. -/
theorem mrVerdict_eq (f : Limbs) (n : Nat) (bm1 : U32) (sl : Slots) :
    mrVerdict f n bm1 bm1 sl 0 =
      if val sl.A n = val f n ∨ val sl.A n = val sl.Z n then 1 else 0 := by
  obtain ⟨h1, h2⟩ := cmp_loop sl.A f sl.Z n
  rw [← val_eq_iff] at h1 h2
  unfold mrVerdict
  rw [ite_eq_left (BitVec.le_refl _)]
  simp only [ite_true]
  generalize loop (cmpStep sl.A f sl.Z) 0 n (1, 1) = e at h1 h2 ⊢
  simp only [h1, h2]
  by_cases c1 : val sl.A n = val f n <;> by_cases c2 : val sl.A n = val sl.Z n <;> simp [c1, c2]

/-- Iterations `o > bm1`: accept when `A` equals `NM1`, else reject when it
    equals `R mod N`. -/
theorem mrVerdict_gt (f : Limbs) (n : Nat) {bm1 o : U32} (sl : Slots)
    (h1 : bm1 ≤ o) (h2 : o ≠ bm1) :
    mrVerdict f n bm1 o sl 0 =
      if val sl.A n = val sl.Z n then 1 else if val sl.A n = val f n then 2 else 0 := by
  obtain ⟨c1, c2⟩ := cmp_loop sl.A f sl.Z n
  rw [← val_eq_iff] at c1 c2
  unfold mrVerdict
  rw [ite_eq_left h1]
  simp only [h2, ite_false]
  generalize loop (cmpStep sl.A f sl.Z) 0 n (1, 1) = e at c1 c2 ⊢
  simp only [c1, c2]

/-! ### The steps -/

theorem mrStep_done (mm : MulFn) (q f : Limbs) (n : Nat) (bm1 bend o : U32) {s : MrSt}
    (h : s.st ≠ 0) : mrStep mm q f n bm1 bend o s = s := by
  unfold mrStep; rw [ite_eq_right h]

theorem mrStep_of_sel (mm : MulFn) {q : Limbs} (f : Limbs) (n : Nat) (bm1 : U32) {bend o : U32}
    {s : MrSt} {sel : Sel} (hst : s.st = 0) (h : mrSel q bend o s.sc = sel) :
    mrStep mm q f n bm1 bend o s =
      ⟨if sel.act ≠ 0 then mulStep mm sel.pa sel.pb sel.pd s.sl else s.sl, sel.sc,
        mrVerdict f n bm1 o
          (if sel.act ≠ 0 then mulStep mm sel.pa sel.pb sel.pd s.sl else s.sl) 0⟩ := by
  subst h
  unfold mrStep
  rw [ite_eq_left hst, hst]

/-- Iteration 0: `X = X·Y·R⁻¹`. -/
theorem mrStep_zero (mm : MulFn) (q f : Limbs) (n : Nat) {bm1 : U32} (bend : U32) {s : MrSt}
    (hst : s.st = 0) (hbm : 0 < bm1.toNat) :
    mrStep mm q f n bm1 bend (BitVec.ofNat 32 0) s = ⟨mulStep mm .X .Y .X s.sl, s.sc, 0⟩ := by
  have h : mrSel q bend (BitVec.ofNat 32 0) s.sc = ⟨.X, .Y, .X, 1, s.sc⟩ := by
    unfold mrSel; rw [ite_eq_left (by decide)]
  have hv : ¬ bm1 ≤ BitVec.ofNat 32 0 := by
    rw [ofNat_le_iff (by decide)]; omega
  rw [mrStep_of_sel mm f n bm1 hst h, mrVerdict_lt f n _ _ hv]
  show (⟨if (1 : U32) ≠ 0 then _ else _, _, _⟩ : MrSt) = _
  rw [ite_eq_left (by decide)]

/-- An odd iteration below `bend`: take a bit and square `A`. -/
theorem mrStep_sq (mm : MulFn) (q f : Limbs) (n : Nat) (bm1 : U32) {bend : U32} {s : MrSt}
    {o : Nat} (hst : s.st = 0) (ho : o < 2^32) (hpar : o % 2 = 1) (hbe : o < bend.toNat) :
    mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s =
      ⟨mulStep mm .A .A .A s.sl, scanStep q s.sc,
        mrVerdict f n bm1 (BitVec.ofNat 32 o) (mulStep mm .A .A .A s.sl) 0⟩ := by
  have c1 : ¬ (BitVec.ofNat 32 o = (0 : U32)) := by
    rw [ofNat_eq_iff ho]; show ¬ o = 0; omega
  have c2 : BitVec.ofNat 32 o < bend := (ofNat_lt_iff ho bend).mpr hbe
  have c3 : BitVec.ofNat 32 o &&& 1 = 1 :=
    BitVec.eq_of_toNat_eq (by rw [ofNat_and_one ho, hpar]; rfl)
  have h : mrSel q bend (BitVec.ofNat 32 o) s.sc = ⟨.A, .A, .A, 1, scanStep q s.sc⟩ := by
    unfold mrSel; rw [ite_eq_right c1, ite_eq_left c2, ite_eq_left c3]
  rw [mrStep_of_sel mm f n bm1 hst h]
  show (⟨if (1 : U32) ≠ 0 then _ else _, _, mrVerdict f n bm1 _ (if (1 : U32) ≠ 0 then _ else _) 0⟩
    : MrSt) = _
  rw [ite_eq_left (by decide)]

/-- An even iteration below `bend`: multiply `A` by `X` if the bit is set. -/
theorem mrStep_mul (mm : MulFn) (q f : Limbs) (n : Nat) (bm1 : U32) {bend : U32} {s : MrSt}
    {o : Nat} (hst : s.st = 0) (ho : o < 2^32) (h0 : 0 < o) (hpar : o % 2 = 0)
    (hbe : o < bend.toNat) :
    mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s =
      ⟨if s.sc.top ≠ 0 then mulStep mm .A .X .A s.sl else s.sl, s.sc,
        mrVerdict f n bm1 (BitVec.ofNat 32 o)
          (if s.sc.top ≠ 0 then mulStep mm .A .X .A s.sl else s.sl) 0⟩ := by
  have c1 : ¬ (BitVec.ofNat 32 o = (0 : U32)) := by
    rw [ofNat_eq_iff ho]; show ¬ o = 0; omega
  have c2 : BitVec.ofNat 32 o < bend := (ofNat_lt_iff ho bend).mpr hbe
  have c3 : ¬ (BitVec.ofNat 32 o &&& 1 = 1) := by
    intro h
    have := congrArg BitVec.toNat h
    rw [ofNat_and_one ho, hpar] at this
    exact absurd this (by decide)
  have h : mrSel q bend (BitVec.ofNat 32 o) s.sc = ⟨.A, .X, .A, s.sc.top, s.sc⟩ := by
    unfold mrSel; rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right c3]
  rw [mrStep_of_sel mm f n bm1 hst h]

/-- An iteration from `bend` on: square `A`. -/
theorem mrStep_tail (mm : MulFn) (q f : Limbs) (n : Nat) (bm1 : U32) {bend : U32} {s : MrSt}
    {o : Nat} (hst : s.st = 0) (ho : o < 2^32) (h0 : 0 < o) (hbe : bend.toNat ≤ o) :
    mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s =
      ⟨mulStep mm .A .A .A s.sl, s.sc,
        mrVerdict f n bm1 (BitVec.ofNat 32 o) (mulStep mm .A .A .A s.sl) 0⟩ := by
  have c1 : ¬ (BitVec.ofNat 32 o = (0 : U32)) := by
    rw [ofNat_eq_iff ho]; show ¬ o = 0; omega
  have c2 : ¬ (BitVec.ofNat 32 o < bend) := by rw [ofNat_lt_iff ho]; omega
  have h : mrSel q bend (BitVec.ofNat 32 o) s.sc = ⟨.A, .A, .A, 1, s.sc⟩ := by
    unfold mrSel; rw [ite_eq_right c1, ite_eq_right c2]
  rw [mrStep_of_sel mm f n bm1 hst h]
  show (⟨if (1 : U32) ≠ 0 then _ else _, _, mrVerdict f n bm1 _ (if (1 : U32) ≠ 0 then _ else _) 0⟩
    : MrSt) = _
  rw [ite_eq_left (by decide)]

/-! ### The ladder -/

/-- A bit pair, iterations `o` (odd) and `o+1`, both below `bend` and the
    first below `bm1`. -/
theorem mr_pair (mm : MulFn) (q f : Limbs) (n : Nat) {bm1 bend : U32} {s : MrSt} {o : Nat}
    (hst : s.st = 0) (ho : o + 1 < 2^32) (hpar : o % 2 = 1) (hbe : o + 1 < bend.toNat)
    (hbm : o < bm1.toNat) :
    mrStep mm q f n bm1 bend (BitVec.ofNat 32 (o+1))
        (mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s) =
      ⟨if (scanStep q s.sc).top ≠ 0 then mulStep mm .A .X .A (mulStep mm .A .A .A s.sl)
        else mulStep mm .A .A .A s.sl,
       scanStep q s.sc,
       mrVerdict f n bm1 (BitVec.ofNat 32 (o+1))
        (if (scanStep q s.sc).top ≠ 0 then mulStep mm .A .X .A (mulStep mm .A .A .A s.sl)
          else mulStep mm .A .A .A s.sl) 0⟩ := by
  have hv : ¬ bm1 ≤ BitVec.ofNat 32 o := by rw [ofNat_le_iff (by omega)]; omega
  rw [mrStep_sq mm q f n bm1 hst (by omega) hpar (by omega), mrVerdict_lt f n _ _ hv]
  rw [mrStep_mul mm q f n bm1 rfl ho (by omega) (by omega) hbe]

/-- The ladder invariant with exponent prefix `P` and `rem` bits to go: the
    round is still running, `X` holds the Montgomery form of the base, `A`
    that of `x^P`, and `NM1` is untouched. -/
structure MrInv (N n xv : Nat) (q Zv : Limbs) (s : MrSt) (P rem : Nat) : Prop where
  st : s.st = 0
  X : val s.sl.X n = xv * 2^(32*n) % N
  A : val s.sl.A n = xv^P * 2^(32*n) % N
  Z : s.sl.Z = Zv
  sc : ScanInv q s.sc rem

/-- A bit pair preserves the ladder invariant, up to the verdict of its
    second iteration. -/
theorem mr_pair_inv {mm : MulFn} {N n : Nat} (hspec : MontSpec mm N n) (hodd : N % 2 = 1)
    (hM : N ≤ 2^(32*n)) {q f Zv : Limbs} {bm1 bend : U32} {s : MrSt} {o xv P rem : Nat}
    (h : MrInv N n xv q Zv s P (rem + 1)) (hrem : rem < 32 * n)
    (ho : o + 1 < 2^32) (hpar : o % 2 = 1) (hbe : o + 1 < bend.toNat) (hbm : o < bm1.toNat) :
    ∃ sl sc, mrStep mm q f n bm1 bend (BitVec.ofNat 32 (o+1))
        (mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s) =
        ⟨sl, sc, mrVerdict f n bm1 (BitVec.ofNat 32 (o+1)) sl 0⟩ ∧
      MrInv N n xv q Zv ⟨sl, sc, 0⟩ (2 * P + val q n / 2^rem % 2) rem := by
  obtain ⟨hscan, htop⟩ := scanStep_inv h.sc hrem
  refine ⟨_, _, mr_pair mm q f n h.st ho hpar hbe hbm, rfl, ?_, ?_, ?_, hscan⟩
  · show val (ite _ _ _ : Slots).X n = _
    split <;> exact h.X
  · exact ladder_pair hspec hodd hM htop (Nat.mod_lt _ (by decide)) h.X h.A
  · show (ite _ _ _ : Slots).Z = _
    split <;> exact h.Z

/-- The bit pairs before the comparison iteration: after `t ≤ 32n-1` bits
    `A` is the Montgomery form of `x^(q / 2^(32n-t))`. -/
theorem mr_pairs {mm : MulFn} {N n : Nat} (hspec : MontSpec mm N n) (hodd : N % 2 = 1)
    (hM : N ≤ 2^(32*n)) {q f Zv : Limbs} {bm1 bend : U32}
    (hbm : bm1.toNat = 64 * n) (hbe : bend.toNat = 64 * n + 1) (h32 : 64 * n + 1 < 2^32)
    {xv : Nat} {s : MrSt} (h : MrInv N n xv q Zv s 0 (32 * n)) (t : Nat) (ht : t + 1 ≤ 32 * n) :
    MrInv N n xv q Zv
      (loop (fun o s => mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s) 1 (2 * t) s)
      (val q n / 2^(32 * n - t)) (32 * n - t) := by
  induction t with
  | zero =>
    have h0 : val q n / 2^(32 * n - 0) = 0 := Nat.div_eq_of_lt (val_lt q n)
    rw [h0]
    exact h
  | succ t ih =>
    have hI := ih (by omega)
    have hb : 64 * n + 1 < 2^32 := h32
    have e1 : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
    have e2 : 32 * n - t = (32 * n - (t + 1)) + 1 := by omega
    have e3 : 1 + (2 * t + 1) = 1 + 2 * t + 1 := by omega
    rw [e1, loop, loop, e3]
    rw [e2] at hI
    obtain ⟨sl, sc, hstep, hinv⟩ := mr_pair_inv hspec hodd hM (f := f) (bm1 := bm1) (bend := bend)
      (o := 1 + 2 * t) hI (by omega) (by omega) (by omega) (by omega) (by omega)
    have hv : ¬ bm1 ≤ BitVec.ofNat 32 (1 + 2 * t + 1) := by
      rw [ofNat_le_iff (by omega)]; omega
    show MrInv N n xv q Zv (mrStep mm q f n bm1 bend (BitVec.ofNat 32 (1 + 2 * t + 1))
      (mrStep mm q f n bm1 bend (BitVec.ofNat 32 (1 + 2 * t)) _)) _ _
    rw [hstep, mrVerdict_lt f n _ _ hv, prefix_step (val q n) (32 * n - (t + 1))]
    exact hinv

/-! ### The squarings -/

/-- Comparing `A`, the Montgomery form of a reduced `y`, with `R mod N` and
    with `NM1 = N - (R mod N)` decides `y = 1` and `y = N-1`. -/
theorem cmp_mont {N n : Nat} (hodd : N % 2 = 1) (h3 : 3 ≤ N) {A f Z : Limbs} {y : Nat}
    (hy : y < N) (hA : val A n = y * 2^(32*n) % N) (hf : val f n = 2^(32*n) % N)
    (hZ : val Z n = N - 2^(32*n) % N) :
    (val A n = val f n ↔ y = 1) ∧ (val A n = val Z n ↔ y = N - 1) := by
  constructor
  · rw [hA, hf]
    have := mont_eq_iff hodd n hy (by omega : 1 < N)
    rwa [Nat.one_mul] at this
  · rw [hA, hZ, ← mont_neg_one h3 (pow2_mod_ne_zero hodd h3 (32*n))]
    exact mont_eq_iff hodd n hy (by omega)

/-- The iterations after the comparison iteration: starting with `A` the
    Montgomery form of `y`, `cnt` further iterations end accepted exactly
    when `mrLoop` does. -/
theorem mr_tail {mm : MulFn} {N n : Nat} (hspec : MontSpec mm N n) (hodd : N % 2 = 1)
    (h3 : 3 ≤ N) (hM : N ≤ 2^(32*n)) {q f : Limbs} {bm1 bend : U32}
    (hf : val f n = 2^(32*n) % N) (cnt : Nat) :
    ∀ (lo : Nat) (s : MrSt) (y : Nat), bend.toNat ≤ lo → bm1.toNat < lo → lo + cnt ≤ 2^32 →
      val s.sl.Z n = N - 2^(32*n) % N → (s.st = 0 → val s.sl.A n = y * 2^(32*n) % N) →
      ((loop (fun o s => mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s) lo cnt s).st = 1 ↔
        if s.st = 0 then mrLoop N cnt y = true else s.st = 1) := by
  induction cnt with
  | zero =>
    intro lo s y _ _ _ _ _
    show s.st = 1 ↔ _
    by_cases h : s.st = 0
    · rw [ite_eq_left h, h]
      exact ⟨fun h1 => absurd h1 (by decide), fun h2 => Bool.noConfusion h2⟩
    · rw [ite_eq_right h]
  | succ cnt ih =>
    intro lo s y hbe hbm hlo hZ hA
    rw [loop_succ_head]
    by_cases h : s.st = 0
    · rw [ite_eq_left h]
      have hv1 : bm1 ≤ BitVec.ofNat 32 lo := by rw [ofNat_le_iff (by omega)]; omega
      have hv2 : BitVec.ofNat 32 lo ≠ bm1 := by rw [Ne, ofNat_eq_iff (by omega)]; omega
      have hstep : mrStep mm q f n bm1 bend (BitVec.ofNat 32 lo) s = _ :=
        mrStep_tail mm q f n bm1 h (by omega) (by omega) hbe
      rw [mrVerdict_gt f n _ hv1 hv2] at hstep
      have hsq : val (mulStep mm .A .A .A s.sl).A n = (y * y % N) * 2^(32*n) % N := by
        rw [Nat.mod_mul_mod]
        exact hspec.mul hodd hM (a := s.sl.A) (b := s.sl.A) (s := s.sl.T) (d := s.sl.A)
          (hA h) (hA h)
      have hZ' : val (mulStep mm .A .A .A s.sl).Z n = N - 2^(32*n) % N := hZ
      obtain ⟨c1, c2⟩ := cmp_mont hodd h3 (Nat.mod_lt _ (by omega)) hsq hf hZ'
      have hrec := ih (lo + 1) (mrStep mm q f n bm1 bend (BitVec.ofNat 32 lo) s) (y * y % N)
        (by omega) (by omega) (by omega) (by rw [hstep]; exact hZ')
        (by rw [hstep]; exact fun _ => hsq)
      show (loop _ (lo + 1) cnt (mrStep mm q f n bm1 bend (BitVec.ofNat 32 lo) s)).st = 1 ↔ _
      rw [hrec, hstep]
      show (if (ite _ _ _ : U32) = 0 then _ else (ite _ _ _ : U32) = 1) ↔
        (if y * y % N = N - 1 then true else if y * y % N = 1 then false
          else mrLoop N cnt (y * y % N)) = true
      simp only [c1, c2]
      by_cases a1 : y * y % N = N - 1
      · simp [a1]
      · by_cases a2 : y * y % N = 1
        · rw [a2] at a1
          simp [a1, a2]
        · simp [a1, a2]
    · rw [ite_eq_right h, mrStep_done mm q f n bm1 bend _ h]
      have := ih (lo + 1) s y (by omega) (by omega) (by omega) hZ hA
      rw [ite_eq_right h] at this
      exact this

/-! ### Endpoint -/

/-- **Endpoint of `millerrabin.go`** over an abstract multiply step. For an
    odd candidate `3 ≤ N < R = 2^(32n)`, a base `x < N`, the constants
    `R² mod N` and `R mod N`, any `q` of `n` limbs and any `k ≥ 1` with
    `64n + k < 2^32`, the stored verdict is 1 exactly when the oracle round
    `mrRound` lets the candidate pass, and 0 otherwise. -/
theorem millerRabin_spec {mm : MulFn} {N n : Nat} (hspec : MontSpec mm N n) (hodd : N % 2 = 1)
    (h3 : 3 ≤ N) (hN : N < 2^(32*n)) (x rr f q m : Limbs) (kk : U32)
    (hm : val m n = N) (hx : val x n < N)
    (hrr : val rr n = 2^(32*n) * 2^(32*n) % N) (hf : val f n = 2^(32*n) % N)
    (hk : 1 ≤ kk.toNat) (hops : 64 * n + kk.toNat < 2^32) (sl0 : Slots) :
    millerRabin mm x rr f q m kk n sl0 =
      if mrRound N (val x n) (val q n) kk.toNat then 1 else 0 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hN; omega
    · exact h
  have hMle : N ≤ 2^(32*n) := Nat.le_of_lt hN
  -- set-up
  have hinit := mrInit_loop x rr f m sl0 n
  generalize hr : loop (mrInitStep x rr f m) 0 n (sl0, 0) = r at hinit
  have hX0 : val r.1.X n = val x n := val_congr hinit.X
  have hY0 : val r.1.Y n = val rr n := val_congr hinit.Y
  have hA0 : val r.1.A n = val f n := val_congr hinit.A
  have hZ0 : val r.1.Z n = N - 2^(32*n) % N := by
    have := mrInit_nm1 hinit (by rw [hf, hm]; exact Nat.mod_lt _ (by omega))
    rw [hm, hf] at this
    exact this
  -- loop bounds
  have hnw : (BitVec.ofNat 32 n : U32).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hbm : (BitVec.ofNat 32 n * 64 : U32).toNat = 64 * n := by
    rw [BitVec.toNat_mul, hnw]
    show n * 64 % 2^32 = _
    omega
  have hbe : (BitVec.ofNat 32 n * 64 + 1 : U32).toNat = 64 * n + 1 := by
    rw [BitVec.toNat_add, hbm]
    show (64 * n + 1) % 2^32 = _
    omega
  have hop : (BitVec.ofNat 32 n * 64 + kk : U32).toNat =
      1 + (2 * (32 * n - 1) + (2 + (kk.toNat - 1))) := by
    rw [BitVec.toNat_add, hbm]; omega
  simp only [millerRabin, hr]
  rw [hop, loop_add _ 0 1 (2 * (32 * n - 1) + (2 + (kk.toNat - 1))),
    loop_add _ (0 + 1) (2 * (32 * n - 1)) (2 + (kk.toNat - 1)),
    loop_add _ (0 + 1 + 2 * (32 * n - 1)) 2 (kk.toNat - 1)]
  generalize (BitVec.ofNat 32 n * 64 : U32) = bm1 at hbm hbe ⊢
  generalize bm1 + 1 = bend at hbe ⊢
  -- iteration 0
  have h0 : loop (fun o s => mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s) 0 1
        ⟨r.1, ⟨BitVec.ofNat 32 n, 0, 0, 0⟩, 0⟩ =
      ⟨mulStep mm .X .Y .X r.1, ⟨BitVec.ofNat 32 n, 0, 0, 0⟩, 0⟩ :=
    mrStep_zero mm q f n bend rfl (by omega)
  rw [h0]
  have hinv1 : MrInv N n (val x n) q r.1.Z
      ⟨mulStep mm .X .Y .X r.1, ⟨BitVec.ofNat 32 n, 0, 0, 0⟩, 0⟩ 0 (32 * n) := by
    refine ⟨rfl, ?_, ?_, rfl, ⟨?_, ?_, ?_⟩⟩
    · have := hspec.toMont hodd hMle (a := r.1.X) (b := r.1.Y) (s := r.1.T) (d := r.1.X)
        (by rw [hX0]; exact hx) (by rw [hY0]; exact hrr)
      rw [hX0] at this
      exact this
    · show val r.1.A n = _
      rw [hA0, hf, Nat.pow_zero, Nat.one_mul]
    · show (0 : U32).toNat < 32; decide
    · show 32 * (BitVec.ofNat 32 n : U32).toNat + 0 = _
      rw [hnw]; omega
    · intro h; exact absurd h (show ¬ 0 < (0 : U32).toNat by decide)
  -- the bit pairs before the comparison iteration
  have hpairs := mr_pairs hspec hodd hMle (f := f) hbm hbe (by omega) hinv1 (32 * n - 1) (by omega)
  generalize loop (fun o s => mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s) (0 + 1)
    (2 * (32 * n - 1)) ⟨mulStep mm .X .Y .X r.1, ⟨BitVec.ofNat 32 n, 0, 0, 0⟩, 0⟩ = s2 at hpairs ⊢
  -- the last bit pair, with the comparison
  have e1 : 32 * n - (32 * n - 1) = 0 + 1 := by omega
  rw [e1] at hpairs
  obtain ⟨sl, sc, hstep, hinv⟩ := mr_pair_inv hspec hodd hMle (f := f) (bm1 := bm1) (bend := bend)
    (o := 0 + 1 + 2 * (32 * n - 1)) hpairs (by omega) (by omega) (by omega) (by omega) (by omega)
  have hC : loop (fun o s => mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s)
      (0 + 1 + 2 * (32 * n - 1)) 2 s2 = ⟨sl, sc, mrVerdict f n bm1 bm1 sl 0⟩ := by
    have eo : BitVec.ofNat 32 (0 + 1 + 2 * (32 * n - 1) + 1) = bm1 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hbm]; omega)
    rw [eo] at hstep
    rw [← hstep, ← eo]
    rfl
  rw [hC, mrVerdict_eq]
  -- A is the Montgomery form of y = x^q mod N
  have hAC : val sl.A n = (val x n ^ val q n % N) * 2^(32*n) % N := by
    have := hinv.A
    rw [← prefix_step, Nat.pow_zero, Nat.div_one] at this
    rw [Nat.mod_mul_mod]
    exact this
  have hZC : val sl.Z n = N - 2^(32*n) % N := by rw [hinv.Z]; exact hZ0
  obtain ⟨c1, c2⟩ := cmp_mont hodd h3 (Nat.mod_lt _ (by omega)) hAC hf hZC
  have htail := mr_tail hspec hodd h3 hMle (q := q) (bm1 := bm1) (bend := bend) hf (kk.toNat - 1)
    (0 + 1 + 2 * (32 * n - 1) + 2)
    ⟨sl, sc, if val sl.A n = val f n ∨ val sl.A n = val sl.Z n then 1 else 0⟩
    (val x n ^ val q n % N) (by omega) (by omega) (by omega) hZC (fun _ => hAC)
  -- the verdict
  have hfin : (loop (fun o s => mrStep mm q f n bm1 bend (BitVec.ofNat 32 o) s)
      (0 + 1 + 2 * (32 * n - 1) + 2) (kk.toNat - 1)
      ⟨sl, sc, if val sl.A n = val f n ∨ val sl.A n = val sl.Z n then 1 else 0⟩).st = 1 ↔
      mrRound N (val x n) (val q n) kk.toNat = true := by
    rw [htail]
    show (if (ite _ _ _ : U32) = 0 then _ else (ite _ _ _ : U32) = 1) ↔
      (if val x n ^ val q n % N = 1 ∨ val x n ^ val q n % N = N - 1 then true
        else mrLoop N (kk.toNat - 1) (val x n ^ val q n % N)) = true
    simp only [c1, c2]
    by_cases a : val x n ^ val q n % N = 1 ∨ val x n ^ val q n % N = N - 1
    · simp [a]
    · simp [a]
  by_cases hb : mrRound N (val x n) (val q n) kk.toNat = true
  · rw [ite_eq_left (hfin.mpr hb), ite_eq_left hb]
  · rw [ite_eq_right (fun h => hb (hfin.mp h)), ite_eq_right hb]

/-- **Endpoint of `millerrabin.go`** with the kernel's own multiply step
    (`montMulCore`), under the kernel's contract. -/
theorem millerRabin_kernel (m x rr f q : Limbs) (mp kk : U32) (n : Nat) (sl0 : Slots)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (h3 : 3 ≤ val m n) (hx : val x n < val m n)
    (hrr : val rr n = 2^(32*n) * 2^(32*n) % val m n) (hf : val f n = 2^(32*n) % val m n)
    (hk : 1 ≤ kk.toNat) (hops : 64 * n + kk.toNat < 2^32) :
    millerRabin (fun a b s d => montMulCore a b m mp n s d) x rr f q m kk n sl0 =
      if mrRound (val m n) (val x n) (val q n) kk.toNat then 1 else 0 :=
  millerRabin_spec (montMulCore_montSpec m mp n hinv) (inv_odd hinv) h3 (val_lt m n) x rr f q m kk
    rfl hx hrr hf hk hops sl0

/-- The same endpoint against `(*millerRabin).round` of `prime.go`. -/
theorem millerRabin_scalar (m x rr f q : Limbs) (mp kk : U32) (n : Nat) (sl0 : Slots)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (h3 : 3 ≤ val m n) (hx : val x n < val m n)
    (hrr : val rr n = 2^(32*n) * 2^(32*n) % val m n) (hf : val f n = 2^(32*n) % val m n)
    (hk : 1 ≤ kk.toNat) (hops : 64 * n + kk.toNat < 2^32) :
    millerRabin (fun a b s d => montMulCore a b m mp n s d) x rr f q m kk n sl0 =
      if scalarRound (val m n) (val x n) (val q n) kk.toNat then 1 else 0 := by
  rw [scalarRound_eq h3]
  exact millerRabin_kernel m x rr f q mp kk n sl0 hinv h3 hx hrr hf hk hops

/-! ### The round as the strong probable prime condition -/

theorem sq_pow (N y i : Nat) : y^(2^(i+1)) % N = (y * y % N)^(2^i) % N := by
  rw [Nat.pow_succ, Nat.mul_comm, Nat.pow_mul, Nat.pow_two, Nat.pow_mod]

/-- The loop accepts exactly when one of the next `cnt` squares is `N-1`:
    after a square equal to 1 no later square is `N-1`. -/
theorem mrLoop_iff {N : Nat} (h3 : 3 ≤ N) (cnt : Nat) :
    ∀ y, mrLoop N cnt y = true ↔ ∃ i, i < cnt ∧ y^(2^(i+1)) % N = N - 1 := by
  induction cnt with
  | zero =>
    intro y
    exact ⟨fun h => Bool.noConfusion h, fun ⟨i, hi, _⟩ => by omega⟩
  | succ cnt ih =>
    intro y
    show (if y * y % N = N - 1 then true else if y * y % N = 1 then false
      else mrLoop N cnt (y * y % N)) = true ↔ _
    have hlt : y * y % N < N := Nat.mod_lt _ (by omega)
    by_cases a1 : y * y % N = N - 1
    · rw [ite_eq_left a1]
      refine ⟨fun _ => ⟨0, by omega, ?_⟩, fun _ => rfl⟩
      rw [sq_pow, Nat.pow_zero, Nat.pow_one, Nat.mod_mod]
      exact a1
    · rw [ite_eq_right a1]
      by_cases a2 : y * y % N = 1
      · rw [ite_eq_left a2]
        refine ⟨fun h => Bool.noConfusion h, fun ⟨i, _, hi⟩ => ?_⟩
        rw [sq_pow, a2, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < N)] at hi
        omega
      · rw [ite_eq_right a2, ih]
        constructor
        · rintro ⟨i, hi, h⟩
          exact ⟨i + 1, by omega, by rw [sq_pow]; exact h⟩
        · rintro ⟨i, hi, h⟩
          rw [sq_pow] at h
          rcases i with _ | i
          · rw [Nat.pow_zero, Nat.pow_one, Nat.mod_mod] at h
            exact absurd h a1
          · exact ⟨i, by omega, h⟩

/-- For `N ≥ 3` and `k ≥ 1`, the round passes exactly when `x^q ≡ 1` or
    `x^(q·2^j) ≡ -1 (mod N)` for some `j < k`: the strong probable prime
    condition to base `x` when `N-1 = q·2^k`. -/
theorem mrRound_iff {N : Nat} (h3 : 3 ≤ N) (x q k : Nat) (hk : 1 ≤ k) :
    mrRound N x q k = true ↔ x^q % N = 1 ∨ ∃ j, j < k ∧ x^(q * 2^j) % N = N - 1 := by
  show (if x^q % N = 1 ∨ x^q % N = N - 1 then true else mrLoop N (k - 1) (x^q % N)) = true ↔ _
  have hpow : ∀ i, (x^q % N)^(2^(i+1)) % N = x^(q * 2^(i+1)) % N := by
    intro i; rw [← Nat.pow_mod, ← Nat.pow_mul]
  by_cases a : x^q % N = 1 ∨ x^q % N = N - 1
  · rw [ite_eq_left a]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rcases a with a | a
    · exact Or.inl a
    · exact Or.inr ⟨0, by omega, by rw [Nat.pow_zero, Nat.mul_one]; exact a⟩
  · rw [ite_eq_right a, mrLoop_iff h3]
    constructor
    · rintro ⟨i, hi, h⟩
      exact Or.inr ⟨i + 1, by omega, by rw [← hpow]; exact h⟩
    · rintro (h | ⟨j, hj, h⟩)
      · exact absurd (Or.inl h) a
      · rcases j with _ | j
        · rw [Nat.pow_zero, Nat.mul_one] at h
          exact absurd (Or.inr h) a
        · exact ⟨j, by omega, by rw [hpow]; exact h⟩

end Arith.Mont
