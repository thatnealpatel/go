import Proofs.Arith.Mont.Basic

/-! The word-serial Montgomery multiplication (CIOS) of
`src/math/big/_gen/kernels/montmul.go`, transcribed statement group by
statement group on u32 limbs with Go's wrapping u64 arithmetic, and its
arithmetic: no u64 intermediate wraps, the outer-loop invariant, and the
endpoint `r < m`, `r·R ≡ A·B (mod m)`.

Line numbers refer to `montmul.go`. The multiply step inside `montexp.go`
(lines 115-202) and `millerrabin.go` (lines 133-220) is the same statement
sequence with the carry named `cy`, the operands and the destination read
from and written to scratch slots, and the modulus read from the record.

The model is one thread's arithmetic on the values it reads. Addresses
(`ao`, `bo`, `do`, `to`, `tn`), bounds and the launch are not modelled:
`a`, `b`, `m` are the operand and modulus limbs, `s` is the thread's `n+1`
scratch words (`s j` is `s[to+j]`, `s n` is `s[tn]`) and `d` the destination
slot. -/
namespace Arith.Mont

/-- Lines 44-55, iteration `j1 = j` of the multiply-accumulate loop, on the
    pair (scratch, `c`). -/
def macStep (a : Limbs) (bw : U64) (j : Nat) (st : Limbs × U64) : Limbs × U64 :=
  let pr : U64 := (a j).setWidth 64                  -- w = p[ao+j1]; pr = uint64(w)
  let pr : U64 := pr * bw                            -- pr = pr * bw
  let t : U64 := (st.1 j).setWidth 64                -- w = s[to+j1]; t = uint64(w)
  let pr : U64 := pr + t                             -- pr = pr + t
  let pr : U64 := pr + st.2                          -- pr = pr + c
  (upd st.1 j (pr.setWidth 32), pr >>> (32 : Nat))   -- s[to+j1] = uint32(pr); c = pr >> 32

/-- Lines 39-62: `s += a·b[i]` on `n+1` words; returns the scratch and `th`,
    the carry out of the top word. -/
def macPhase (a : Limbs) (bw : U64) (n : Nat) (s : Limbs) : Limbs × U64 :=
  let r := loop (macStep a bw) 0 n (s, 0)            -- c = 0; for j1 := zero; j1 < n; j1++
  let t : U64 := (r.1 n).setWidth 64                 -- w = s[tn]; t = uint64(w)
  let t : U64 := t + r.2                             -- t = t + c
  (upd r.1 n (t.setWidth 32), t >>> (32 : Nat))      -- s[tn] = uint32(t); th = t >> 32

/-- Lines 73-84, iteration `j2 = j` of the reduction loop: add `u·m[j]` and
    store one word down. -/
def redStep (m : Limbs) (uw : U64) (j : Nat) (st : Limbs × U64) : Limbs × U64 :=
  let pr : U64 := (m j).setWidth 64                  -- w = m[j2]; pr = uint64(w)
  let pr : U64 := pr * uw                            -- pr = pr * uw
  let t : U64 := (st.1 j).setWidth 64                -- ix = to + j2; w = s[ix]; t = uint64(w)
  let pr : U64 := pr + t                             -- pr = pr + t
  let pr : U64 := pr + st.2                          -- pr = pr + c
  (upd st.1 (j - 1) (pr.setWidth 32),                -- ix = ix - 1; s[ix] = uint32(pr)
    pr >>> (32 : Nat))                               -- c = pr >> 32

/-- Lines 63-95: `s = (s + th·2^(32(n+1)) + u·m) / 2^32` with `u = s[0]·mp`. -/
def redPhase (m : Limbs) (mp : U32) (n : Nat) (s : Limbs) (th : U64) : Limbs :=
  let w : U32 := s 0                                 -- w = s[to]
  let u : U32 := w * mp                              -- u = w * mp
  let uw : U64 := u.setWidth 64                      -- uw = uint64(u)
  let t : U64 := w.setWidth 64                       -- t = uint64(w)
  let pr : U64 := (m 0).setWidth 64                  -- w = m[0]; pr = uint64(w)
  let pr : U64 := pr * uw                            -- pr = pr * uw
  let pr : U64 := pr + t                             -- pr = pr + t
  let c : U64 := pr >>> (32 : Nat)                   -- c = pr >> 32
  let r := loop (redStep m uw) 1 (n - 1) (s, c)      -- for j2 := one; j2 < n; j2++
  let t : U64 := (r.1 n).setWidth 64                 -- w = s[tn]; t = uint64(w)
  let t : U64 := t + r.2                             -- t = t + c
  let s1 := upd r.1 (n - 1) (t.setWidth 32)          -- w = uint32(t); ix = tn - 1; s[ix] = w
  let c : U64 := t >>> (32 : Nat)                    -- c = t >> 32
  let th : U64 := th + c                             -- th = th + c
  upd s1 n (th.setWidth 32)                          -- w = uint32(th); s[tn] = w

/-- Lines 39-95: iteration `i` of the outer loop. -/
def outerStep (a b m : Limbs) (mp : U32) (n : Nat) (i : Nat) (s : Limbs) : Limbs :=
  let bw : U64 := (b i).setWidth 64                  -- ix = bo + i; w = p[ix]; bw = uint64(w)
  let r := macPhase a bw n s
  redPhase m mp n r.1 r.2

/-- Lines 99-109, iteration `j3 = j` of the trial subtraction, on the pair
    (destination, `br`). -/
def subStep (s m : Limbs) (j : Nat) (st : Limbs × U64) : Limbs × U64 :=
  let t : U64 := (s j).setWidth 64                   -- w = s[to+j3]; t = uint64(w)
  let pr : U64 := (m j).setWidth 64                  -- w = m[j3]; pr = uint64(w)
  let t : U64 := t - pr                              -- t = t - pr
  let t : U64 := t - st.2                            -- t = t - br
  (upd st.1 j (t.setWidth 32), t >>> (63 : Nat))     -- br = t >> 63; p[do+j3] = uint32(t)

/-- Lines 97-120: store `s - m` in the destination, then overwrite it with
    `s` when the subtraction borrowed out of the top word. -/
def finish (s m : Limbs) (n : Nat) (d : Limbs) : Limbs :=
  let r := loop (subStep s m) 0 n (d, 0)             -- br = 0; for j3 := zero; j3 < n; j3++
  let w : U32 := s n                                 -- w = s[tn]
  let u : U32 := r.2.setWidth 32                     -- u = uint32(br)
  if w < u then                                      -- if w < u
    loop (fun j d => upd d j (s j)) 0 n r.1          -- for j4: p[do+j4] = s[to+j4]
  else r.1

/-- Lines 35-120: the whole multiplication. Returns the final scratch and
    the destination slot. -/
def montMulCore (a b m : Limbs) (mp : U32) (n : Nat) (s d : Limbs) : Limbs × Limbs :=
  let s := loop (fun j s => upd s j 0) 0 (n + 1) s   -- for j0 := to; j0 < te; j0++ { s[j0] = 0 }
  let s := loop (outerStep a b m mp n) 0 n s         -- for i := zero; i < n; i++
  (s, finish s m n d)

/-! ### Multiply-accumulate -/

/-- State of the multiply-accumulate loop before iteration `j`. -/
def MacInv (a s : Limbs) (bw : U64) (j : Nat) (r : Limbs × U64) : Prop :=
  val r.1 j + 2^(32*j) * r.2.toNat = val s j + val a j * bw.toNat ∧
  r.2.toNat < 2^32 ∧ ∀ k, j ≤ k → r.1 k = s k

/-- Per-step u64 bound of lines 46-52: with `c < 2^32` the value
    `a[j]·bw + s[j] + c` is below `2^64`, so `pr` holds it exactly. -/
theorem macStep_nowrap (a : Limbs) (bw : U64) (j : Nat) (st : Limbs × U64)
    (hb : bw.toNat < 2^32) (hc : st.2.toNat < 2^32) :
    (a j).toNat * bw.toNat + (st.1 j).toNat + st.2.toNat < 2^64 ∧
    ((macStep a bw j st).1 j).toNat + 2^32 * (macStep a bw j st).2.toNat =
      (a j).toNat * bw.toNat + (st.1 j).toNat + st.2.toNat ∧
    (macStep a bw j st).2.toNat < 2^32 := by
  have h := mac_nowrap (a j) (st.1 j) bw st.2 hb hc
  refine ⟨h.1, ?_, hi_lt _⟩
  simp only [macStep, upd_same]
  rw [lo_add_hi, h.2]

theorem macStep_inv {a s : Limbs} {bw : U64} {j : Nat} {r : Limbs × U64}
    (hb : bw.toNat < 2^32) (h : MacInv a s bw j r) : MacInv a s bw (j+1) (macStep a bw j r) := by
  obtain ⟨hv, hc, hf⟩ := h
  obtain ⟨_, hw, hlt⟩ := macStep_nowrap a bw j r hb hc
  refine ⟨?_, hlt, ?_⟩
  · have e1 : val (macStep a bw j r).1 j = val r.1 j := by
      simp only [macStep]; exact val_upd_ge _ _ (Nat.le_refl j)
    rw [val, val, val, e1, pow32_succ]
    rw [hf j (Nat.le_refl j)] at hw
    generalize ((macStep a bw j r).1 j).toNat = lo at hw ⊢
    generalize (macStep a bw j r).2.toNat = hi at hw ⊢
    grind
  · intro k hk
    simp only [macStep]
    rw [upd_other _ _ _ _ (by omega)]
    exact hf k (by omega)

theorem mac_loop (a s : Limbs) (bw : U64) (hb : bw.toNat < 2^32) (j : Nat) :
    MacInv a s bw j (loop (macStep a bw) 0 j (s, 0)) := by
  induction j with
  | zero => exact ⟨by simp [loop, val], by simp [loop], fun k _ => rfl⟩
  | succ j ih =>
    rw [loop, Nat.zero_add]
    exact macStep_inv hb ih

/-- Lines 39-62 add `a·bw` to the `n+1` scratch words exactly, with the
    carry out `th ≤ 1`. -/
theorem macPhase_val (a s : Limbs) (bw : U64) (n : Nat) (hb : bw.toNat < 2^32) :
    val (macPhase a bw n s).1 (n+1) + 2^(32*(n+1)) * (macPhase a bw n s).2.toNat =
      val s (n+1) + val a n * bw.toNat ∧
    (macPhase a bw n s).2.toNat ≤ 1 := by
  obtain ⟨hv, hc, hf⟩ := mac_loop a s bw hb n
  simp only [macPhase]
  generalize loop (macStep a bw) 0 n (s, 0) = r at hv hc hf ⊢
  have hfn := hf n (Nat.le_refl n)
  have ht := addc_nowrap (r.1 n) r.2 hc
  have hs := lo_add_hi ((r.1 n).setWidth 64 + r.2)
  have hw := (s n).isLt
  rw [val_succ, val_succ s, val_upd_ge _ _ (Nat.le_refl n), upd_same, pow32_succ]
  rw [hfn] at ht hs ⊢
  rw [ht] at hs
  constructor
  · generalize (((s n).setWidth 64 + r.2).setWidth 32 : U32).toNat = lo at hs
    generalize (((s n).setWidth 64 + r.2) >>> (32 : Nat)).toNat = hi at hs
    grind
  · rw [toNat_hi, ht]; omega

/-! ### Reduction -/

/-- State of the reduction loop after `cnt` iterations (`j2 = 1 .. cnt`). -/
def RedInv (m s : Limbs) (u : Nat) (cnt : Nat) (r : Limbs × U64) : Prop :=
  2^32 * val r.1 cnt + 2^(32*(cnt+1)) * r.2.toNat = val s (cnt+1) + u * val m (cnt+1) ∧
  r.2.toNat < 2^32 ∧ ∀ k, cnt ≤ k → r.1 k = s k

/-- Per-step u64 bound of lines 74-80. -/
theorem redStep_nowrap (m : Limbs) (uw : U64) (j : Nat) (st : Limbs × U64)
    (hu : uw.toNat < 2^32) (hc : st.2.toNat < 2^32) :
    (m j).toNat * uw.toNat + (st.1 j).toNat + st.2.toNat < 2^64 ∧
    ((redStep m uw j st).1 (j - 1)).toNat + 2^32 * (redStep m uw j st).2.toNat =
      (m j).toNat * uw.toNat + (st.1 j).toNat + st.2.toNat ∧
    (redStep m uw j st).2.toNat < 2^32 := by
  have h := mac_nowrap (m j) (st.1 j) uw st.2 hu hc
  refine ⟨h.1, ?_, hi_lt _⟩
  simp only [redStep, upd_same]
  rw [lo_add_hi, h.2]

theorem redStep_inv {m s : Limbs} {uw : U64} {cnt : Nat} {r : Limbs × U64}
    (hu : uw.toNat < 2^32) (h : RedInv m s uw.toNat cnt r) :
    RedInv m s uw.toNat (cnt+1) (redStep m uw (cnt + 1) r) := by
  obtain ⟨hv, hc, hf⟩ := h
  obtain ⟨_, hw, hlt⟩ := redStep_nowrap m uw (cnt + 1) r hu hc
  have ej : cnt + 1 - 1 = cnt := by omega
  rw [ej] at hw
  refine ⟨?_, hlt, ?_⟩
  · have e1 : val (redStep m uw (cnt + 1) r).1 cnt = val r.1 cnt := by
      simp only [redStep, ej]; exact val_upd_ge _ _ (Nat.le_refl cnt)
    rw [val_succ, val_succ s (cnt+1), val_succ m (cnt+1), e1, pow32_succ (cnt+1), pow32_succ cnt]
    rw [hf (cnt + 1) (by omega)] at hw
    rw [pow32_succ] at hv
    generalize ((redStep m uw (cnt + 1) r).1 cnt).toNat = lo at hw ⊢
    generalize (redStep m uw (cnt + 1) r).2.toNat = hi at hw ⊢
    grind
  · intro k hk
    simp only [redStep, ej]
    rw [upd_other _ _ _ _ (by omega)]
    exact hf k (by omega)

theorem red_loop (m s : Limbs) (uw c : U64) (hu : uw.toNat < 2^32) (hc : c.toNat < 2^32)
    (h0 : 2^32 * c.toNat = (s 0).toNat + uw.toNat * (m 0).toNat) (cnt : Nat) :
    RedInv m s uw.toNat cnt (loop (redStep m uw) 1 cnt (s, c)) := by
  induction cnt with
  | zero =>
    refine ⟨?_, hc, fun k _ => rfl⟩
    simpa [loop, val] using h0
  | succ cnt ih =>
    rw [loop, Nat.add_comm 1 cnt]
    exact redStep_inv hu ih

/-- Lines 63-95 for `n ≥ 1`: with `m[0]·mp ≡ -1 (mod 2^32)` the phase divides
    `s + th·2^(32(n+1)) + u·m` by `2^32` exactly, for some word `u`. The top
    word receives `th + c ≤ 2`, so nothing is truncated whatever `s` is. -/
theorem redPhase_val (m s : Limbs) (mp : U32) (n : Nat) (th : U64) (hn : 0 < n)
    (hinv : (m 0).toNat * mp.toNat % 2^32 = 2^32 - 1) (hth : th.toNat ≤ 1) :
    ∃ u, u < 2^32 ∧
      val (redPhase m mp n s th) (n+1) * 2^32 =
        val s (n+1) + 2^(32*(n+1)) * th.toNat + u * val m n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- u and the first product
  let uw : U64 := (s 0 * mp).setWidth 64
  have hu : uw.toNat < 2^32 := by show ((s 0 * mp).setWidth 64 : U64).toNat < _
                                  rw [toNat_zext]; exact (s 0 * mp).isLt
  have huw : uw.toNat = (s 0 * mp).toNat := toNat_zext _
  let pr : U64 := (m 0).setWidth 64 * uw + (s 0).setWidth 64
  have hpr : pr.toNat = (m 0).toNat * uw.toNat + (s 0).toNat := (mac0_nowrap (m 0) (s 0) uw hu).2
  have hlow : pr.toNat % 2^32 = 0 := by rw [hpr, huw]; exact red_low_zero (s 0) (m 0) mp hinv
  have hc0 : (pr >>> (32 : Nat)).toNat < 2^32 := hi_lt pr
  have h0 : 2^32 * (pr >>> (32 : Nat)).toNat = (s 0).toNat + uw.toNat * (m 0).toNat := by
    have := lo_add_hi pr
    rw [toNat_lo, hlow, hpr] at this
    rw [Nat.mul_comm uw.toNat]; omega
  obtain ⟨hv, hc, hf⟩ := red_loop m s uw (pr >>> (32 : Nat)) hu hc0 h0 k
  refine ⟨uw.toNat, hu, ?_⟩
  have ek : k + 1 - 1 = k := by omega
  show val (redPhase m mp (k+1) s th) (k+1+1) * 2^32 = _
  simp only [redPhase, ek]
  change val (upd (upd (loop (redStep m uw) 1 k (s, pr >>> (32 : Nat))).1 k _) (k+1) _)
    (k+1+1) * 2^32 = _
  generalize loop (redStep m uw) 1 k (s, pr >>> (32 : Nat)) = r at hv hc hf ⊢
  have hfk := hf (k+1) (by omega)
  rw [hfk]
  have ht := addc_nowrap (s (k+1)) r.2 hc
  have hs := lo_add_hi ((s (k+1)).setWidth 64 + r.2)
  have hhi : (((s (k+1)).setWidth 64 + r.2) >>> (32 : Nat)).toNat ≤ 1 := by
    have := (s (k+1)).isLt
    rw [toNat_hi, ht]; omega
  have hth2 : ((th + ((s (k+1)).setWidth 64 + r.2) >>> (32 : Nat)).setWidth 32 : U32).toNat =
      th.toNat + (((s (k+1)).setWidth 64 + r.2) >>> (32 : Nat)).toNat := by
    rw [toNat_lo, BitVec.toNat_add]; omega
  rw [val_succ, val_succ _ k, upd_same, hth2, upd_other _ _ _ _ (by omega), upd_same,
    val_upd_ge _ _ (by omega), val_upd_ge _ _ (Nat.le_refl k)]
  rw [ht] at hs
  rw [val_succ s (k+1), pow32_succ (k+1), pow32_succ k]
  rw [pow32_succ] at hv
  generalize (((s (k+1)).setWidth 64 + r.2).setWidth 32 : U32).toNat = lo at hs
  generalize (((s (k+1)).setWidth 64 + r.2) >>> (32 : Nat)).toNat = hi at hs
  grind

/-! ### The carries stay in range

The per-step bounds above assume `c < 2^32`. These lemmas discharge that
assumption for every state the loops reach, and cover the remaining u64
additions (lines 57-62 and 86-95). -/

theorem mac_carry_lt (a s : Limbs) (bw : U64) (j : Nat) :
    (loop (macStep a bw) 0 j (s, 0)).2.toNat < 2^32 := by
  cases j with
  | zero => show (0 : U64).toNat < 2^32; decide
  | succ j => exact hi_lt _

theorem red_carry_lt (m s : Limbs) (uw c : U64) (hc : c.toNat < 2^32) (cnt : Nat) :
    (loop (redStep m uw) 1 cnt (s, c)).2.toNat < 2^32 := by
  cases cnt with
  | zero => exact hc
  | succ cnt => exact hi_lt _

/-- Lines 57-62 and 86-95: `t = uint64(w) + c` does not wrap and its high
    word is at most 1; with `th ≤ 1`, `th + (t >> 32) ≤ 2` neither wraps nor
    is truncated by `uint32`. -/
theorem top_nowrap (w : U32) (c th : U64) (hc : c.toNat < 2^32) (hth : th.toNat ≤ 1) :
    (w.setWidth 64 + c).toNat = w.toNat + c.toNat ∧
    ((w.setWidth 64 + c) >>> (32 : Nat)).toNat ≤ 1 ∧
    (th + (w.setWidth 64 + c) >>> (32 : Nat)).toNat =
      th.toNat + ((w.setWidth 64 + c) >>> (32 : Nat)).toNat ∧
    ((th + (w.setWidth 64 + c) >>> (32 : Nat)).setWidth 32 : U32).toNat =
      th.toNat + ((w.setWidth 64 + c) >>> (32 : Nat)).toNat := by
  have hw := w.isLt
  have ht := addc_nowrap w c hc
  have hhi : ((w.setWidth 64 + c) >>> (32 : Nat)).toNat ≤ 1 := by rw [toNat_hi, ht]; omega
  refine ⟨ht, hhi, ?_, ?_⟩
  · rw [BitVec.toNat_add]; omega
  · rw [toNat_lo, BitVec.toNat_add]; omega

/-! ### The outer loop -/

/-- One outer iteration: `T' · 2^32 = T + A·b[i] + u·m` exactly on the `n+1`
    scratch words, for some word `u`. No bound on `T` is needed. -/
theorem outerStep_val (a b m : Limbs) (mp : U32) (n i : Nat) (s : Limbs) (hn : 0 < n)
    (hinv : (m 0).toNat * mp.toNat % 2^32 = 2^32 - 1) :
    ∃ u, u < 2^32 ∧
      val (outerStep a b m mp n i s) (n+1) * 2^32 =
        val s (n+1) + val a n * (b i).toNat + u * val m n := by
  have hb : ((b i).setWidth 64 : U64).toNat < 2^32 := by rw [toNat_zext]; exact (b i).isLt
  obtain ⟨hv, hth⟩ := macPhase_val a s ((b i).setWidth 64) n hb
  obtain ⟨u, hu, hr⟩ := redPhase_val m (macPhase a ((b i).setWidth 64) n s).1 mp n
    (macPhase a ((b i).setWidth 64) n s).2 hn hinv hth
  refine ⟨u, hu, ?_⟩
  rw [toNat_zext] at hv
  simp only [outerStep]
  rw [hr, hv]

/-- The outer-loop invariant before iteration `i`: the scratch value `T`
    satisfies `T · 2^(32i) = A · (B mod 2^(32i)) + U · m` for some
    `U < 2^(32i)` (`val b i` is `B mod 2^(32i)`). -/
def OuterInv (a b m : Limbs) (n i : Nat) (s : Limbs) : Prop :=
  ∃ U, U < 2^(32*i) ∧ val s (n+1) * 2^(32*i) = val a n * val b i + U * val m n

theorem outerStep_inv {a b m : Limbs} {mp : U32} {n i : Nat} {s : Limbs} (hn : 0 < n)
    (hinv : (m 0).toNat * mp.toNat % 2^32 = 2^32 - 1) (h : OuterInv a b m n i s) :
    OuterInv a b m n (i+1) (outerStep a b m mp n i s) := by
  obtain ⟨U, hU, hT⟩ := h
  obtain ⟨u, hu, hs⟩ := outerStep_val a b m mp n i s hn hinv
  refine ⟨U + 2^(32*i) * u, ?_, ?_⟩
  · rw [pow32_succ]
    have : 2^(32*i) * u ≤ 2^(32*i) * (2^32 - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_sub, Nat.mul_one] at this
    have hp : 0 < 2^(32*i) := Nat.two_pow_pos _
    omega
  · rw [val_succ b, pow32_succ]
    grind

theorem zero_loop (s : Limbs) (k : Nat) : val (loop (fun j s => upd s j 0) 0 k s) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loop, Nat.zero_add, val, upd_same, val_upd_ge _ _ (Nat.le_refl k), ih]
    simp

theorem outer_loop (a b m : Limbs) (mp : U32) (n : Nat) (s : Limbs) (hn : 0 < n)
    (hinv : (m 0).toNat * mp.toNat % 2^32 = 2^32 - 1) (hs : val s (n+1) = 0) (i : Nat) :
    OuterInv a b m n i (loop (outerStep a b m mp n) 0 i s) := by
  induction i with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    show val s (n+1) * 2^(32*0) = _
    rw [hs]; simp [val]
  | succ i ih =>
    rw [loop, Nat.zero_add]
    exact outerStep_inv hn hinv ih

/-- The bound the code maintains during the loop: the scratch value stays
    below `A + m`, hence below `2R`, and its top word is `0` or `1`. -/
theorem OuterInv.bound {a b m : Limbs} {n i : Nat} {s : Limbs} (h : OuterInv a b m n i s)
    (hm : 0 < val m n) : val s (n+1) < val a n + val m n ∧ (s n).toNat ≤ 1 := by
  obtain ⟨U, hU, hT⟩ := h
  have hb := val_lt b i
  have hp : 0 < 2^(32*i) := Nat.two_pow_pos _
  have h1 : val a n * val b i ≤ val a n * 2^(32*i) := Nat.mul_le_mul_left _ (Nat.le_of_lt hb)
  have h2 : U * val m n < 2^(32*i) * val m n := Nat.mul_lt_mul_of_pos_right hU hm
  have h3 : val s (n+1) * 2^(32*i) < (val a n + val m n) * 2^(32*i) := by
    rw [Nat.add_mul, Nat.mul_comm (val m n)]; omega
  have hlt : val s (n+1) < val a n + val m n := Nat.lt_of_mul_lt_mul_right h3
  refine ⟨hlt, ?_⟩
  have ha := val_lt a n
  have hmlt := val_lt m n
  rw [val] at hlt
  have hR : 0 < 2^(32*n) := Nat.two_pow_pos _
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(32*n))
  omega

/-! ### The conditional subtraction -/

/-- State of the trial subtraction before iteration `j`. -/
def SubInv (s m : Limbs) (j : Nat) (r : Limbs × U64) : Prop :=
  val r.1 j + val m j = val s j + 2^(32*j) * r.2.toNat ∧ r.2.toNat ≤ 1

theorem subStep_inv {s m : Limbs} {j : Nat} {r : Limbs × U64} (h : SubInv s m j r) :
    SubInv s m (j+1) (subStep s m j r) := by
  obtain ⟨hv, hbr⟩ := h
  obtain ⟨hw, hlt⟩ := sub_word (s j) (m j) r.2 hbr
  refine ⟨?_, hlt⟩
  have e1 : val (subStep s m j r).1 j = val r.1 j := by
    simp only [subStep]; exact val_upd_ge _ _ (Nat.le_refl j)
  have e2 : ((subStep s m j r).1 j).toNat =
      (((s j).setWidth 64 - (m j).setWidth 64 - r.2).setWidth 32 : U32).toNat := by
    simp only [subStep, upd_same]
  have e3 : (subStep s m j r).2.toNat =
      (((s j).setWidth 64 - (m j).setWidth 64 - r.2) >>> (63 : Nat)).toNat := rfl
  rw [val, val, val, e1, e2, e3, pow32_succ]
  generalize (((s j).setWidth 64 - (m j).setWidth 64 - r.2).setWidth 32 : U32).toNat = lo at hw
  generalize (((s j).setWidth 64 - (m j).setWidth 64 - r.2) >>> (63 : Nat)).toNat = br' at hw
  grind

theorem sub_loop (s m d : Limbs) (j : Nat) : SubInv s m j (loop (subStep s m) 0 j (d, 0)) := by
  induction j with
  | zero => exact ⟨by simp [loop, val], by simp [loop]⟩
  | succ j ih =>
    rw [loop, Nat.zero_add]
    exact subStep_inv ih

theorem copy_loop (s d : Limbs) (n : Nat) :
    ∀ j, j < n → loop (fun j d => upd d j (s j)) 0 n d j = s j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [loop, Nat.zero_add]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [upd_other _ _ _ _ (by omega)]; exact ih j hlt
    · exact upd_same _ _ _

/-- Lines 97-120 on a scratch value `T < 2m`: the destination receives
    `T` if `T < m` and `T - m` otherwise. -/
theorem finish_val (s m d : Limbs) (n : Nat) (hT : val s (n+1) < 2 * val m n) :
    val (finish s m n d) n < val m n ∧
    (val (finish s m n d) n = val s (n+1) ∨ val (finish s m n d) n + val m n = val s (n+1)) := by
  obtain ⟨hv, hbr⟩ := sub_loop s m d n
  simp only [finish]
  generalize loop (subStep s m) 0 n (d, 0) = r at hv hbr ⊢
  have hd := val_lt r.1 n
  have hl := val_lt s n
  have hm := val_lt m n
  have hu : (r.2.setWidth 32 : U32).toNat = r.2.toNat := by rw [toNat_lo]; omega
  rw [val_succ] at hT ⊢
  split
  · rename_i hlt
    rw [BitVec.lt_def, hu] at hlt
    have hbr1 : r.2.toNat = 1 := by omega
    have htop : (s n).toNat = 0 := by omega
    rw [val_congr (copy_loop s r.1 n)]
    rw [hbr1] at hv
    rw [htop] at hT ⊢
    omega
  · rename_i hge
    rw [BitVec.lt_def, hu] at hge
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbr with h0 | h1
    · rw [h0] at hv
      have : (s n).toNat = 0 ∨ 1 ≤ (s n).toNat := by omega
      rcases this with t0 | t1
      · rw [t0] at hT ⊢; omega
      · have := Nat.mul_le_mul_left (2^(32*n)) t1
        omega
    · rw [h1] at hv hge
      have : (s n).toNat = 1 ∨ 2 ≤ (s n).toNat := by omega
      rcases this with t1 | t2
      · rw [t1] at hT ⊢; omega
      · have := Nat.mul_le_mul_left (2^(32*n)) t2
        omega

/-! ### Endpoint -/

/-- `m·mp ≡ -1 (mod 2^32)` for the whole modulus is the same condition on its
    low limb. -/
theorem inv_low (m : Limbs) (mp : U32) (n : Nat) (hn : 0 < n)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1) :
    (m 0).toNat * mp.toNat % 2^32 = 2^32 - 1 := by
  have h := val_limb m hn
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h
  rw [← h, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  exact hinv

/-- `m·mp ≡ -1 (mod 2^32)` forces `m` odd. -/
theorem inv_odd {M mp : Nat} (hinv : M * mp % 2^32 = 2^32 - 1) : M % 2 = 1 := by
  have h1 : M * mp % 2 = 1 := by omega
  rw [Nat.mul_mod] at h1
  rcases Nat.mod_two_eq_zero_or_one M with h | h
  · rw [h] at h1; simp at h1
  · exact h

/-- The scratch after the outer loop of `montMulCore`: `T·R = A·B + U·m`
    with `U < R`, and `T < 2m` under the contract `A·B < m·R`. -/
theorem montMulCore_scratch (a b m : Limbs) (mp : U32) (n : Nat) (s d : Limbs)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (hprod : val a n * val b n < val m n * 2^(32*n)) :
    OuterInv a b m n n (montMulCore a b m mp n s d).1 ∧
    val (montMulCore a b m mp n s d).1 (n+1) < 2 * val m n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [val] at hprod
    · exact h
  have hinv0 := inv_low m mp n hn hinv
  have hO := outer_loop a b m mp n (loop (fun j s => upd s j 0) 0 (n + 1) s) hn hinv0
    (zero_loop s (n+1)) n
  refine ⟨hO, ?_⟩
  obtain ⟨U, hU, hT⟩ := hO
  change val (montMulCore a b m mp n s d).1 (n+1) * 2^(32*n) = _ at hT
  have hR : 0 < 2^(32*n) := Nat.two_pow_pos _
  have hm : 0 < val m n := by
    rcases Nat.eq_zero_or_pos (val m n) with h | h
    · rw [h] at hprod; simp at hprod
    · exact h
  have h2 : U * val m n < 2^(32*n) * val m n := Nat.mul_lt_mul_of_pos_right hU hm
  apply Nat.lt_of_mul_lt_mul_right (a := 2^(32*n))
  rw [hT, Nat.mul_assoc, Nat.two_mul]
  rw [Nat.mul_comm (2^(32*n))] at h2
  omega

/-- **Endpoint of `montmul.go`.** Under the kernel's contract
    (`m·mp ≡ -1 (mod 2^32)` and `A·B < m·R`, `R = 2^(32n)`), the destination
    slot `r` satisfies `r < m` and `r·R ≡ A·B (mod m)`, for every initial
    content of the scratch and of the destination. -/
theorem montMulCore_spec (a b m : Limbs) (mp : U32) (n : Nat) (s d : Limbs)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (hprod : val a n * val b n < val m n * 2^(32*n)) :
    val (montMulCore a b m mp n s d).2 n < val m n ∧
    val (montMulCore a b m mp n s d).2 n * 2^(32*n) % val m n =
      val a n * val b n % val m n := by
  obtain ⟨⟨U, _, hT⟩, hlt⟩ := montMulCore_scratch a b m mp n s d hinv hprod
  obtain ⟨hr, hcase⟩ := finish_val (montMulCore a b m mp n s d).1 m d n hlt
  change val (montMulCore a b m mp n s d).2 n < _ at hr
  change val (montMulCore a b m mp n s d).2 n = _ ∨ val (montMulCore a b m mp n s d).2 n + _ = _
    at hcase
  refine ⟨hr, ?_⟩
  generalize val (montMulCore a b m mp n s d).2 n = r at hr hcase
  generalize val (montMulCore a b m mp n s d).1 (n+1) = T at hT hcase
  rcases hcase with h | h
  · rw [h, hT, Nat.add_mul_mod_self_right]
  · have key : r * 2^(32*n) + 2^(32*n) * val m n = val a n * val b n + U * val m n := by
      subst h; grind
    rw [← Nat.add_mul_mod_self_right (r * 2^(32*n)) (2^(32*n)) (val m n), key,
      Nat.add_mul_mod_self_right]

/-- The same endpoint with `R⁻¹` explicit: `r = A·B·R⁻¹ mod m`, where
    `R⁻¹ = ((m+1)/2)^(32n)`. -/
theorem montMulCore_eq (a b m : Limbs) (mp : U32) (n : Nat) (s d : Limbs)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (hprod : val a n * val b n < val m n * 2^(32*n)) :
    val (montMulCore a b m mp n s d).2 n =
      val a n * val b n * invPow2 (val m n) (32*n) % val m n := by
  obtain ⟨hlt, hmod⟩ := montMulCore_spec a b m mp n s d hinv hprod
  have hR := pow2_mul_invPow2 (inv_odd hinv) (32*n)
  rw [← Nat.mod_eq_of_lt hlt, ← mul_one_mod _ hR, ← Nat.mul_assoc]
  exact mod_mul_congr_left _ hmod

end Arith.Mont
