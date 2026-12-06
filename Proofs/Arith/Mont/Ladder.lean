import Proofs.Arith.Mont.MontMul

/-! What `montexp.go` and `millerrabin.go` share around their multiply step:
an abstract Montgomery multiplication with the endpoint property of
`montMulCore_spec`, the scratch slots it reads and writes, the exponent
scanner (`wi`, `nb`, `ew`, `top`), and the u32 control-flow facts. -/
namespace Arith.Mont

/-! ### The multiply step, abstractly -/

/-- A multiply step: operands `a`, `b`, the scratch `T` and the old
    destination in; the new scratch and the new destination out. -/
abbrev MulFn := Limbs → Limbs → Limbs → Limbs → Limbs × Limbs

/-- The endpoint property of the kernels' multiply step for modulus `M` on
    `n` limbs (`R = 2^(32n)`): operands with `A·B < M·R` give `r < M` with
    `r·R ≡ A·B (mod M)`, whatever the scratch and the destination held. -/
def MontSpec (mm : MulFn) (M n : Nat) : Prop :=
  ∀ a b s d, val a n * val b n < M * 2^(32*n) →
    val (mm a b s d).2 n < M ∧
    val (mm a b s d).2 n * 2^(32*n) % M = val a n * val b n % M

/-- `montMulCore` is such a step. -/
theorem montMulCore_montSpec (m : Limbs) (mp : U32) (n : Nat)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1) :
    MontSpec (fun a b s d => montMulCore a b m mp n s d) (val m n) n :=
  fun a b s d hprod => montMulCore_spec a b m mp n s d hinv hprod

/-- The result of a step is determined: if `A·B ≡ c·R (mod M)` it is
    `c mod M`. -/
theorem MontSpec.eq_of {mm : MulFn} {M n : Nat} (h : MontSpec mm M n) (hodd : M % 2 = 1)
    {a b s d : Limbs} {c : Nat} (hprod : val a n * val b n < M * 2^(32*n))
    (hc : val a n * val b n % M = c * 2^(32*n) % M) :
    val (mm a b s d).2 n = c % M := by
  obtain ⟨hlt, hmod⟩ := h a b s d hprod
  rw [← Nat.mod_eq_of_lt hlt]
  exact mod_cancel (pow2_mul_invPow2 hodd (32*n)) (hmod.trans hc)

theorem prod_lt {a b M R : Nat} (ha : a < M) (hb : b ≤ M) (hM : M ≤ R) : a * b < M * R :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha hb (by omega)) (Nat.mul_le_mul_left M hM)

/-- Montgomery forms multiply: `(uR)(vR) ≡ (uv R)·R`. -/
theorem MontSpec.mul {mm : MulFn} {M n : Nat} (h : MontSpec mm M n) (hodd : M % 2 = 1)
    (hM : M ≤ 2^(32*n)) {a b s d : Limbs} {u v : Nat}
    (ha : val a n = u * 2^(32*n) % M) (hb : val b n = v * 2^(32*n) % M) :
    val (mm a b s d).2 n = u * v * 2^(32*n) % M := by
  have hpos : 0 < M := by omega
  have hprod : val a n * val b n < M * 2^(32*n) :=
    prod_lt (by rw [ha]; exact Nat.mod_lt _ hpos)
      (by rw [hb]; exact Nat.le_of_lt (Nat.mod_lt _ hpos)) hM
  apply h.eq_of hodd hprod
  rw [ha, hb, ← Nat.mul_mod]
  congr 1
  grind

/-- Converting to Montgomery form: `x · (R² mod M) ≡ (x R)·R`. -/
theorem MontSpec.toMont {mm : MulFn} {M n : Nat} (h : MontSpec mm M n) (hodd : M % 2 = 1)
    (hM : M ≤ 2^(32*n)) {a b s d : Limbs}
    (ha : val a n < M) (hb : val b n = 2^(32*n) * 2^(32*n) % M) :
    val (mm a b s d).2 n = val a n * 2^(32*n) % M := by
  have hpos : 0 < M := by omega
  have hprod : val a n * val b n < M * 2^(32*n) :=
    prod_lt ha (by rw [hb]; exact Nat.le_of_lt (Nat.mod_lt _ hpos)) hM
  apply h.eq_of hodd hprod
  rw [hb, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  congr 1
  grind

/-- The Montgomery form of 1: `1 · (R² mod M) ≡ R·R`. -/
theorem MontSpec.oneMont {mm : MulFn} {M n : Nat} (h : MontSpec mm M n) (hodd : M % 2 = 1)
    {a b s d : Limbs}
    (ha : val a n = 1) (hb : val b n = 2^(32*n) * 2^(32*n) % M) :
    val (mm a b s d).2 n = 1 * 2^(32*n) % M := by
  have hpos : 0 < M := by omega
  have hR : 0 < 2^(32*n) := Nat.two_pow_pos _
  have hprod : val a n * val b n < M * 2^(32*n) := by
    rw [ha, hb, Nat.one_mul]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) (Nat.le_mul_of_pos_right M hR)
  apply h.eq_of hodd hprod
  rw [ha, hb, Nat.one_mul, Nat.one_mul, Nat.mod_mod]

/-- Converting out of Montgomery form: `(u R) · 1 ≡ u·R`. -/
theorem MontSpec.fromMont {mm : MulFn} {M n : Nat} (h : MontSpec mm M n) (hodd : M % 2 = 1)
    (hM : M ≤ 2^(32*n)) {a b s d : Limbs} {u : Nat}
    (ha : val a n = u * 2^(32*n) % M) (hb : val b n = 1) :
    val (mm a b s d).2 n = u % M := by
  have hpos : 0 < M := by omega
  have hprod : val a n * val b n < M * 2^(32*n) :=
    prod_lt (by rw [ha]; exact Nat.mod_lt _ hpos) (by rw [hb]; omega) hM
  apply h.eq_of hodd hprod
  rw [ha, hb, Nat.mul_one, Nat.mod_mod]

/-! ### Scratch slots -/

/-- The operand and destination slots of a thread's scratch. `Z` is the slot
    `ONE` (offset `oo`) of `montexp.go` and the slot `NM1` (offset `no`) of
    `millerrabin.go`. -/
inductive Slot | X | Y | Z | A
  deriving DecidableEq

/-- A thread's scratch: four slots of `n` words and the accumulator `T` of
    `n+1` words. -/
structure Slots where
  X : Limbs
  Y : Limbs
  Z : Limbs
  A : Limbs
  T : Limbs

def Slots.get (sl : Slots) : Slot → Limbs
  | .X => sl.X
  | .Y => sl.Y
  | .Z => sl.Z
  | .A => sl.A

def Slots.set (sl : Slots) (p : Slot) (v : Limbs) : Slots :=
  match p with
  | .X => { sl with X := v }
  | .Y => { sl with Y := v }
  | .Z => { sl with Z := v }
  | .A => { sl with A := v }

/-- The multiply step `s[pd..] = s[pa..]·s[pb..]·R⁻¹ mod m` through `T`
    (`montexp.go` lines 115-202, `millerrabin.go` lines 133-220). The
    operands are read before the destination is written, so `pd` may be
    `pa` or `pb`. -/
def mulStep (mm : MulFn) (pa pb pd : Slot) (sl : Slots) : Slots :=
  let r := mm (sl.get pa) (sl.get pb) sl.T (sl.get pd)
  { sl.set pd r.2 with T := r.1 }

/-! ### The exponent scanner -/

/-- The scanner variables: word index, bits left in `ew`, the current word
    shifted so that its next bit is on top, and the last bit taken. -/
structure Scan where
  wi : U32
  nb : U32
  ew : U32
  top : U32

/-- Take the next exponent bit, most significant first (`montexp.go` lines
    96-104, `millerrabin.go` lines 117-125). -/
def scanStep (y : Limbs) (sc : Scan) : Scan :=
  let sc1 : Scan :=
    if sc.nb = 0 then                                 -- if nb == 0
      let wi : U32 := sc.wi - 1                       -- wi = wi - 1
      { sc with wi := wi, ew := y wi.toNat, nb := 32 }  -- ew = c[eo+wi]; nb = 32
    else sc
  { sc1 with
    top := sc1.ew >>> (31 : Nat)                      -- top = ew >> 31
    ew := sc1.ew <<< (1 : Nat)                        -- ew = ew << 1
    nb := sc1.nb - 1 }                                -- nb = nb - 1

/-- Scanner state with `rem` exponent bits still to take: they are the low
    `nb` bits of word `wi` (held on top of `ew`) and the words below it. -/
def ScanInv (y : Limbs) (sc : Scan) (rem : Nat) : Prop :=
  sc.nb.toNat < 32 ∧ 32 * sc.wi.toNat + sc.nb.toNat = rem ∧
  (0 < sc.nb.toNat → sc.ew.toNat = (y sc.wi.toNat).toNat * 2^(32 - sc.nb.toNat) % 2^32)

theorem top_bit (w k : Nat) (hk : k ≤ 31) : w * 2^k % 2^32 / 2^31 = w / 2^(31 - k) % 2 := by
  have e1 : (2:Nat)^32 = 2^(32 - k) * 2^k := by rw [← Nat.pow_add]; congr 1; omega
  have e2 : (2:Nat)^31 = 2^k * 2^(31 - k) := by rw [← Nat.pow_add]; congr 1; omega
  have e3 : (2:Nat)^(32 - k) = 2^(31 - k) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  rw [e1, Nat.mul_mod_mul_right, e2, Nat.mul_comm _ (2^k),
    Nat.mul_div_mul_left _ _ (Nat.two_pow_pos k), e3, Nat.mod_mul_right_div_self]

/-- Bit `j` of limb `i` is bit `32i+j` of the number. -/
theorem val_bit (y : Limbs) {e i j : Nat} (hi : i < e) (hj : j < 32) :
    val y e / 2^(32*i + j) % 2 = (y i).toNat / 2^j % 2 := by
  have e1 : (2:Nat)^32 = 2^j * 2^(32 - j) := by rw [← Nat.pow_add]; congr 1; omega
  have hd : 2 ∣ 2^(32 - j) := by
    have : (2:Nat)^(32 - j) = 2^(31 - j) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
    exact ⟨2^(31 - j), by rw [this, Nat.mul_comm]⟩
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← val_limb y hi, e1, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ hd]

theorem scanStep_inv {y : Limbs} {e : Nat} {sc : Scan} {rem : Nat}
    (h : ScanInv y sc (rem + 1)) (hrem : rem < 32 * e) :
    ScanInv y (scanStep y sc) rem ∧ (scanStep y sc).top.toNat = val y e / 2^rem % 2 := by
  obtain ⟨hnb, hrm, hew⟩ := h
  -- the state after the conditional load
  have hload : ∃ sc1 : Scan, scanStep y sc =
        { sc1 with top := sc1.ew >>> (31 : Nat), ew := sc1.ew <<< (1 : Nat), nb := sc1.nb - 1 } ∧
      1 ≤ sc1.nb.toNat ∧ sc1.nb.toNat ≤ 32 ∧ 32 * sc1.wi.toNat + sc1.nb.toNat = rem + 1 ∧
      sc1.ew.toNat = (y sc1.wi.toNat).toNat * 2^(32 - sc1.nb.toNat) % 2^32 := by
    by_cases h0 : sc.nb = 0
    · have hz : sc.nb.toNat = 0 := by rw [h0]; rfl
      have hwi : (sc.wi - 1).toNat = sc.wi.toNat - 1 := by
        have := sc.wi.isLt
        rw [BitVec.toNat_sub]
        show (2^32 - 1 + sc.wi.toNat) % 2^32 = _
        omega
      refine ⟨{ sc with wi := sc.wi - 1, ew := y (sc.wi - 1).toNat, nb := 32 }, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [scanStep, h0, ite_true]
      · show 1 ≤ (32 : U32).toNat; decide
      · show (32 : U32).toNat ≤ 32; decide
      · show 32 * (sc.wi - 1).toNat + (32 : U32).toNat = rem + 1
        rw [hwi]
        show 32 * (sc.wi.toNat - 1) + 32 = rem + 1
        omega
      · show (y (sc.wi - 1).toNat).toNat =
          (y (sc.wi - 1).toNat).toNat * 2^(32 - (32 : U32).toNat) % 2^32
        have := (y (sc.wi - 1).toNat).isLt
        show _ = _ * 2^0 % 2^32
        omega
    · have hz : sc.nb.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq hz)
      refine ⟨sc, ?_, by omega, by omega, hrm, hew (by omega)⟩
      simp only [scanStep, h0, ite_false]
  obtain ⟨sc1, hstep, h1, h32, hrm1, hew1⟩ := hload
  rw [hstep]
  have hnb1 : (sc1.nb - 1).toNat = sc1.nb.toNat - 1 := by
    have := sc1.nb.isLt
    rw [BitVec.toNat_sub]
    show (2^32 - 1 + sc1.nb.toNat) % 2^32 = _
    omega
  have hwi : sc1.wi.toNat < e := by omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show (sc1.nb - 1).toNat < 32
    omega
  · show 32 * sc1.wi.toNat + (sc1.nb - 1).toNat = rem
    omega
  · show 0 < (sc1.nb - 1).toNat →
      (sc1.ew <<< (1 : Nat)).toNat = (y sc1.wi.toNat).toNat * 2^(32 - (sc1.nb - 1).toNat) % 2^32
    intro _
    have e1 : 32 - (sc1.nb - 1).toNat = 32 - sc1.nb.toNat + 1 := by omega
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hew1, e1, Nat.mod_mul_mod, Nat.pow_add,
      Nat.mul_assoc]
  · show (sc1.ew >>> (31 : Nat)).toNat = _
    have e2 : rem = 32 * sc1.wi.toNat + (sc1.nb.toNat - 1) := by omega
    have e3 : 31 - (32 - sc1.nb.toNat) = sc1.nb.toNat - 1 := by omega
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hew1, top_bit _ _ (by omega), e3, e2,
      val_bit y hwi (by omega)]

/-- The exponent prefix gains the bit taken: with `P = y / 2^(rem+1)` the
    next prefix is `2P + bit`. -/
theorem prefix_step (y rem : Nat) : y / 2^rem = 2 * (y / 2^(rem + 1)) + y / 2^rem % 2 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-- What the control statements of one loop iteration decide (`montexp.go`
    lines 80-113, `millerrabin.go` lines 105-131): the operand slots, the
    destination slot, whether to multiply, and the scanner afterwards. -/
structure Sel where
  pa : Slot
  pb : Slot
  pd : Slot
  act : U32
  sc : Scan

/-- One exponent bit on the slots: `A` squared and then, if the bit `top` is
    set, multiplied by `X`, takes `A` from the Montgomery form of `x^P` to
    that of `x^(2P+bit)`. -/
theorem ladder_pair {mm : MulFn} {M n : Nat} (hspec : MontSpec mm M n) (hodd : M % 2 = 1)
    (hM : M ≤ 2^(32*n)) {sl : Slots} {xv P bit : Nat} {top : U32}
    (htop : top.toNat = bit) (hbit : bit < 2)
    (hX : val sl.X n = xv * 2^(32*n) % M) (hA : val sl.A n = xv^P * 2^(32*n) % M) :
    val (if top ≠ 0 then mulStep mm .A .X .A (mulStep mm .A .A .A sl)
        else mulStep mm .A .A .A sl).A n = xv^(2 * P + bit) * 2^(32*n) % M := by
  have hsq : val (mulStep mm .A .A .A sl).A n = xv^P * xv^P * 2^(32*n) % M :=
    hspec.mul hodd hM (a := sl.A) (b := sl.A) (s := sl.T) (d := sl.A) hA hA
  split
  · rename_i hne
    have hb1 : bit = 1 := by
      have : top.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
      omega
    have hmul : val (mulStep mm .A .X .A (mulStep mm .A .A .A sl)).A n =
        xv^P * xv^P * xv * 2^(32*n) % M :=
      hspec.mul hodd hM (a := (mulStep mm .A .A .A sl).A) (b := sl.X)
        (s := (mulStep mm .A .A .A sl).T) (d := (mulStep mm .A .A .A sl).A) hsq hX
    rw [hb1, Nat.pow_succ, Nat.two_mul, Nat.pow_add]
    exact hmul
  · rename_i hne
    have hb0 : bit = 0 := by
      have : top.toNat = 0 := by rw [Classical.not_not.mp hne]; rfl
      omega
    rw [hb0, Nat.add_zero, Nat.two_mul, Nat.pow_add]
    exact hsq

/-! ### u32 control flow -/

theorem ofNat_lt_iff {i : Nat} (hi : i < 2^32) (b : U32) :
    (BitVec.ofNat 32 i < b) ↔ i < b.toNat := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem ofNat_le_iff {i : Nat} (hi : i < 2^32) (b : U32) :
    (b ≤ BitVec.ofNat 32 i) ↔ b.toNat ≤ i := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem ofNat_eq_iff {i : Nat} (hi : i < 2^32) (b : U32) :
    (BitVec.ofNat 32 i = b) ↔ i = b.toNat := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

/-- `k & 1` is the parity of the loop counter. -/
theorem ofNat_and_one {i : Nat} (hi : i < 2^32) :
    (BitVec.ofNat 32 i &&& (1 : U32)).toNat = i % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  exact Nat.and_one_is_mod i

/-! ### Small facts about values -/

/-- A slot holding the word 1 followed by zeros has value 1. -/
theorem val_one {o : Limbs} {n : Nat} (hn : 0 < n) (h0 : o 0 = 1)
    (h : ∀ j, 0 < j → j < n → o j = 0) : val o n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [val_succ, h0]; rfl
    · rw [val_succ, ih hpos (fun j hj hjn => h j hj (by omega)), h n hpos (Nat.lt_succ_self n)]
      rfl

end Arith.Mont
