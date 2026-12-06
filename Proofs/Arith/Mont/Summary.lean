import Proofs.Arith.Mont.MontExp
import Proofs.Arith.Mont.MillerRabin
import Proofs.PtxProof

/-! Endpoint theorems for the arithmetic of the Montgomery kernels
`src/math/big/_gen/kernels/{montmul,montexp,millerrabin}.go`, restated with
their full hypothesis lists.

## What these theorems are about

They are about Lean functions that transcribe the kernels' statements on
the values one thread reads: u32 limbs as `BitVec 32`, u64 temporaries as
`BitVec 64` with Go's wrapping `+ - *`, truncation `uint32(·)`
(`setWidth 32`), extension `uint64(·)` (`setWidth 64`) and shifts. They are
not about the Go source text, the compiled PTX, addresses, bounds checks,
threads or launches: connecting each loop iteration of the source to the
step functions below is a separate obligation. A limb vector is a function
`Nat → BitVec 32` read at indices `< n`; `val x n` is its value
(`val_eq_inputValue`, `val_eq_decode` relate it to `Proofs/PtxProof.lean`).
Loop counters used only as limb indices are `Nat`; counters and bounds the
kernel computes with (`k`, `o`, `ops`, `last`, `bm1`, `bend`, `wi`, `nb`)
are `BitVec 32`, the counter of iteration `i` being `BitVec.ofNat 32 i`.

## Map from Lean to Go lines

The multiply step is the same statement sequence in the three kernels, up
to names (`c` is `cy` in the other two), the buffers the operands, the
modulus and the destination live in, and loop variable numbering:

| Lean          | montmul.go | montexp.go | millerrabin.go | what                         |
|---------------|-----------:|-----------:|---------------:|------------------------------|
| `montMulCore` | 35-37      | 115-117    | 133-135        | `s[to..te) = 0`, then below  |
| `outerStep`   | 38-96      | 118-177    | 136-195        | loop `i`: one limb of `b`    |
| `macPhase`    | 39-62      | 119-142    | 137-160        | `s += a·b[i]`, `th`          |
| `macStep`     | 44-55      | 124-135    | 142-153        | `pr = a[j]·bw + s[j] + c`    |
| `redPhase`    | 63-95      | 143-176    | 161-194        | `u = s[0]·mp`, `s = (s+u·m)/2^32` |
| `redStep`     | 73-84      | 153-165    | 171-183        | `pr = m[j]·u + s[j] + c` to `j-1` |
| `finish`      | 97-120     | 178-202    | 196-220        | trial subtraction, copy back |
| `subStep`     | 99-109     | 180-191    | 198-209        | `t = s[j] - m[j] - br`       |

In `montmul.go` the operands are slots `a[tx]`, `b[tx]` of `p` and the
destination is slot `d[tx]` of `p` (distinct from the operands by the launch
contract). In the other two they are scratch slots chosen by `pa`, `pb`,
`pd`, and the destination may be an operand (`X = X·Y`, `A = A·A`): the
model's `mulStep` reads both operands as values and returns the new
destination, which matches the code because lines 178-202 (196-220) read
only `T` and the modulus.

`montexp.go`:

| Lean            | lines   | what |
|-----------------|--------:|------|
| `expInitStep`   | 63-72   | `X = x`, `Y = R² mod m`, `ONE = 0` |
| `montExp`       | 62-78   | set-up loop, `s[oo] = 1`, `ops`, `last`, `wi = e` |
| `expSel`        | 80-113  | `act`, `pa`, `pb`, `pd` for iteration `k` |
| `scanStep`      | 96-104  | next exponent bit into `top` |
| `expStep`       | 80-203  | `expSel`, then `if act != 0` the multiply step |
| `mulStep`       | 115-202 | the multiply step on slots |
| `montExp` (end) | 205-211 | copy `A` to `z` |

`millerrabin.go`:

| Lean            | lines   | what |
|-----------------|--------:|------|
| `mrInitStep`    | 76-97   | `X = x`, `Y = R² mod N`, `A = R mod N`, `NM1 = N - (R mod N)` |
| `millerRabin`   | 74-102  | set-up loop, `bm1`, `bend`, `ops`, `wi = n` |
| `mrSel`         | 105-131 | `act`, `pa`, `pb`, `pd` for iteration `o` |
| `scanStep`      | 117-125 | next bit of `q` into `top` |
| `mulStep`       | 133-220 | the multiply step on slots |
| `cmpStep`       | 226-237 | compare `A` with `R mod N` (`e1`) and `NM1` (`e2`) |
| `mrVerdict`     | 222-254 | the update of `st` |
| `mrStep`        | 104-255 | `if st == 0`: select, multiply, compare |
| `millerRabin` (end) | 257-261 | `v[tx] = 1` if `st == 1`, else `0` |

The scalar round, on natural numbers: `scalarLoop` and `scalarRound`
transcribe `(*millerRabin).round`, `src/math/big/prime.go` lines 156-163
and 153-166 (one round of `nat.probablyPrimeMillerRabin`, which tests
`y == 1` before `y == nm1` inside the loop); `mrLoop` and `mrRound`
transcribe the kernel's oracle `mrRound`,
`src/math/big/_gen/kernels/millerrabin_test.go` lines 60-69 and 51-70
(which tests `y == nm1` first). `scalarRound_eq` proves them equal for
`N ≥ 3`.

Slot `Z` of `Slots` is `ONE` in `montexp.go` and `NM1` in `millerrabin.go`.

## What is assumed and what is not covered

Each theorem lists its hypotheses; they are the kernels' documented
contracts: `m·mp ≡ -1 (mod 2^32)`, the record constants `R² mod m` and
`R mod N` being those numbers, `x < m`, `A·B < m·R`, `N ≥ 3`, `k ≥ 1`, and
the loop bounds `64e+3`, `64n+k` fitting in a u32. These are
statements about the models. `Proofs/Kern/Kernels` joins them to the
syntax trees the compiler compiles (thread guards, offsets and index
arithmetic, bounds, other threads): `Kern.MontMul.launch`,
`Kern.MontExp.launch`, `Kern.MillerRabin.launch`. Not covered anywhere:
how the host computes the record constants. -/
namespace Arith.Mont.Summary

/-! ### Conventions of `Proofs/PtxProof.lean` -/

/-- `val` is the Add proof's `inputValue`. -/
theorem val_eq_inputValue (x : Limbs) (n : Nat) : val x n = PtxProof.inputValue x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [val_succ, PtxProof.inputValue, ih]
    show _ + 2^(32*n) * _ = _ + (2^32)^n * _
    rw [Nat.pow_mul]

/-- `val x n` is the Add proof's `decode` of the list of the low `n` limbs. -/
theorem val_eq_decode (x : Limbs) (n : Nat) :
    val x n = PtxProof.decode ((List.range n).map x) := by
  have snoc : ∀ (ws : List PtxProof.Word) (w : PtxProof.Word),
      PtxProof.decode (ws ++ [w]) = PtxProof.decode ws + (2^32)^ws.length * w.toNat := by
    intro ws w
    induction ws with
    | nil => simp [PtxProof.decode]
    | cons lo ws ih =>
      simp [PtxProof.decode, ih, Nat.pow_succ', Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, snoc, List.length_map,
      List.length_range, val_succ, ih, Nat.pow_mul]

/-! ### 1. Montgomery multiplication (`montmul.go`, and the multiply step of
the other two kernels) -/

/-- No u64 intermediate of the multiply-accumulate loop wraps: in the state
    before iteration `j` (starting from any scratch and `c = 0`) the value
    `a[j]·b[i] + s[j] + c` is below `2^64`. -/
theorem montmul_mac_nowrap (a s : Limbs) (bi : U32) (j : Nat) :
    (a j).toNat * bi.toNat +
      ((loop (macStep a (bi.setWidth 64)) 0 j (s, 0)).1 j).toNat +
      (loop (macStep a (bi.setWidth 64)) 0 j (s, 0)).2.toNat < 2^64 := by
  have hb : ((bi.setWidth 64 : U64)).toNat < 2^32 := by rw [toNat_zext]; exact bi.isLt
  have h := (macStep_nowrap a (bi.setWidth 64) j (loop (macStep a (bi.setWidth 64)) 0 j (s, 0)) hb
    (mac_carry_lt a s (bi.setWidth 64) j)).1
  rw [toNat_zext] at h
  exact h

/-- No u64 intermediate of the reduction loop wraps: in the state before
    iteration `j2 = cnt+1` (starting from any scratch and any `c < 2^32`) the
    value `m[j2]·u + s[j2] + c` is below `2^64`. -/
theorem montmul_red_nowrap (m s : Limbs) (u : U32) (c : U64) (hc : c.toNat < 2^32) (cnt : Nat) :
    (m (cnt + 1)).toNat * u.toNat +
      ((loop (redStep m (u.setWidth 64)) 1 cnt (s, c)).1 (cnt + 1)).toNat +
      (loop (redStep m (u.setWidth 64)) 1 cnt (s, c)).2.toNat < 2^64 := by
  have hu : ((u.setWidth 64 : U64)).toNat < 2^32 := by rw [toNat_zext]; exact u.isLt
  have h := (redStep_nowrap m (u.setWidth 64) (cnt + 1)
    (loop (redStep m (u.setWidth 64)) 1 cnt (s, c)) hu
    (red_carry_lt m s (u.setWidth 64) c hc cnt)).1
  rw [toNat_zext] at h
  exact h

/-- The first reduction product `m[0]·u + s[0]` (lines 66-70) does not wrap. -/
theorem montmul_red0_nowrap (m0 s0 u : U32) : m0.toNat * u.toNat + s0.toNat < 2^64 := by
  have hu : ((u.setWidth 64 : U64)).toNat < 2^32 := by rw [toNat_zext]; exact u.isLt
  have h := (mac0_nowrap m0 s0 (u.setWidth 64) hu).1
  rw [toNat_zext] at h
  exact h

/-- The outer-loop invariant. After `i ≤ n` limbs of `B`, starting from the
    zeroed scratch, the scratch value `T` (all `n+1` words) satisfies
    `T · 2^(32i) ≡ A · (B mod 2^(32i)) (mod m)`, `T < A + m` and its top word
    is 0 or 1. Only `m·mp ≡ -1 (mod 2^32)` is assumed. -/
theorem montmul_outer_invariant (a b m : Limbs) (mp : U32) (n : Nat) (s : Limbs) (i : Nat)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1) (hi : i ≤ n) :
    val (loop (outerStep a b m mp n) 0 i (loop (fun j s => upd s j 0) 0 (n + 1) s)) (n + 1) *
        2^(32*i) % val m n = val a n * (val b n % 2^(32*i)) % val m n ∧
    val (loop (outerStep a b m mp n) 0 i (loop (fun j s => upd s j 0) 0 (n + 1) s)) (n + 1) <
        val a n + val m n ∧
    ((loop (outerStep a b m mp n) 0 i (loop (fun j s => upd s j 0) 0 (n + 1) s)) n).toNat ≤ 1 := by
  have hodd := inv_odd hinv
  have hm : 0 < val m n := by omega
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [val] at hm
    · exact h
  have hO := outer_loop a b m mp n (loop (fun j s => upd s j 0) 0 (n + 1) s) hn
    (inv_low m mp n hn hinv) (zero_loop s (n+1)) i
  obtain ⟨hlt, htop⟩ := hO.bound hm
  obtain ⟨U, _, hT⟩ := hO
  exact ⟨by rw [hT, Nat.add_mul_mod_self_right, val_mod b hi], hlt, htop⟩

/-- After the outer loop, under the contract `A·B < m·R`, the scratch value
    is below `2m`: one conditional subtraction suffices. -/
theorem montmul_final_bound (a b m : Limbs) (mp : U32) (n : Nat) (s d : Limbs)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (hprod : val a n * val b n < val m n * 2^(32*n)) :
    val (montMulCore a b m mp n s d).1 (n + 1) < 2 * val m n :=
  (montMulCore_scratch a b m mp n s d hinv hprod).2

/-- **MontMul endpoint.** Hypotheses: `m·mp ≡ -1 (mod 2^32)` (`hinv`, which
    forces `m` odd and `n ≥ 1`) and the kernel's contract `A·B < m·R` with
    `R = 2^(32n)` (`hprod`; it holds when `A, B < m`). `A, B, m < R` hold by
    construction for `n`-limb operands. For every initial scratch `s` and
    destination `d`, the destination slot `r` after the multiply satisfies
    `r < m` and `r·R ≡ A·B (mod m)`; equivalently `r = A·B·R⁻¹ mod m` with
    `R⁻¹ = ((m+1)/2)^(32n)`, `R·R⁻¹ ≡ 1 (mod m)`. -/
theorem montmul_endpoint (a b m : Limbs) (mp : U32) (n : Nat) (s d : Limbs)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (hprod : val a n * val b n < val m n * 2^(32*n)) :
    val (montMulCore a b m mp n s d).2 n < val m n ∧
    val (montMulCore a b m mp n s d).2 n * 2^(32*n) % val m n = val a n * val b n % val m n ∧
    val (montMulCore a b m mp n s d).2 n =
      val a n * val b n * invPow2 (val m n) (32*n) % val m n ∧
    2^(32*n) * invPow2 (val m n) (32*n) % val m n = 1 % val m n :=
  ⟨(montMulCore_spec a b m mp n s d hinv hprod).1, (montMulCore_spec a b m mp n s d hinv hprod).2,
    montMulCore_eq a b m mp n s d hinv hprod, pow2_mul_invPow2 (inv_odd hinv) (32*n)⟩

/-- The contract in its simple form: `A, B < m` implies `A·B < m·R`. -/
theorem montmul_contract_of_reduced (a b m : Limbs) (n : Nat)
    (ha : val a n < val m n) (hb : val b n < val m n) :
    val a n * val b n < val m n * 2^(32*n) :=
  prod_lt ha (Nat.le_of_lt hb) (Nat.le_of_lt (val_lt m n))

/-! ### 2. Exponentiation (`montexp.go`) -/

/-- **MontExp endpoint**, with the kernel's own multiply step. Hypotheses:
    `m·mp ≡ -1 (mod 2^32)` (so `m` is odd, `n ≥ 1`), `64e+3 < 2^32`, `x < m`,
    and the record's constant is `R² mod m`. For every exponent `y` of `e`
    limbs and every initial scratch and output slot, the output slot holds
    `x^y mod m`. -/
theorem montexp_endpoint (m x rr y : Limbs) (mp : U32) (n : Nat) (e : U32) (sl0 : Slots)
    (z : Limbs)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (he : 64 * e.toNat + 3 < 2^32)
    (hx : val x n < val m n)
    (hrr : val rr n = 2^(32*n) * 2^(32*n) % val m n) :
    val (montExp (fun a b s d => montMulCore a b m mp n s d) x rr y n e sl0 z) n =
      val x n ^ val y e.toNat % val m n :=
  montExp_kernel m x rr y mp n e sl0 z hinv he hx hrr

/-- For `y = 0` (outside the kernel's contract) the output is `1 mod m`. -/
theorem montexp_zero_exponent (m x rr y : Limbs) (mp : U32) (n : Nat) (e : U32) (sl0 : Slots)
    (z : Limbs)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (he : 64 * e.toNat + 3 < 2^32)
    (hx : val x n < val m n)
    (hrr : val rr n = 2^(32*n) * 2^(32*n) % val m n)
    (hy : val y e.toNat = 0) :
    val (montExp (fun a b s d => montMulCore a b m mp n s d) x rr y n e sl0 z) n =
      1 % val m n := by
  rw [montExp_kernel m x rr y mp n e sl0 z hinv he hx hrr, hy, Nat.pow_zero]

/-- For `m = 1` the output is `0`. -/
theorem montexp_modulus_one (m x rr y : Limbs) (mp : U32) (n : Nat) (e : U32) (sl0 : Slots)
    (z : Limbs)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (he : 64 * e.toNat + 3 < 2^32)
    (hx : val x n < val m n)
    (hrr : val rr n = 2^(32*n) * 2^(32*n) % val m n)
    (hm : val m n = 1) :
    val (montExp (fun a b s d => montMulCore a b m mp n s d) x rr y n e sl0 z) n = 0 := by
  rw [montExp_kernel m x rr y mp n e sl0 z hinv he hx hrr, hm, Nat.mod_one]

/-! ### 3. Miller-Rabin round (`millerrabin.go`) -/

/-- **MillerRabin endpoint**, with the kernel's own multiply step.
    Hypotheses: `N·mp ≡ -1 (mod 2^32)` (so `N` is odd), `N ≥ 3`, `x < N`,
    the record's constants are `R² mod N` and `R mod N`, `k ≥ 1` and
    `64n + k < 2^32`. For every `q` of `n` limbs and every initial scratch
    the stored word is 1 if the round of `prime.go` (`scalarRound`, the
    transcription of `(*millerRabin).round`) passes and 0 otherwise.
    `N - 1 = q·2^k` is not needed for this equality. -/
theorem millerrabin_endpoint (m x rr f q : Limbs) (mp kk : U32) (n : Nat) (sl0 : Slots)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (h3 : 3 ≤ val m n) (hx : val x n < val m n)
    (hrr : val rr n = 2^(32*n) * 2^(32*n) % val m n) (hf : val f n = 2^(32*n) % val m n)
    (hk : 1 ≤ kk.toNat) (hops : 64 * n + kk.toNat < 2^32) :
    millerRabin (fun a b s d => montMulCore a b m mp n s d) x rr f q m kk n sl0 =
      if scalarRound (val m n) (val x n) (val q n) kk.toNat then 1 else 0 :=
  millerRabin_scalar m x rr f q mp kk n sl0 hinv h3 hx hrr hf hk hops

/-- The same endpoint against the kernel's test oracle (`mrRound`). -/
theorem millerrabin_oracle (m x rr f q : Limbs) (mp kk : U32) (n : Nat) (sl0 : Slots)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (h3 : 3 ≤ val m n) (hx : val x n < val m n)
    (hrr : val rr n = 2^(32*n) * 2^(32*n) % val m n) (hf : val f n = 2^(32*n) % val m n)
    (hk : 1 ≤ kk.toNat) (hops : 64 * n + kk.toNat < 2^32) :
    millerRabin (fun a b s d => montMulCore a b m mp n s d) x rr f q m kk n sl0 =
      if mrRound (val m n) (val x n) (val q n) kk.toNat then 1 else 0 :=
  millerRabin_kernel m x rr f q mp kk n sl0 hinv h3 hx hrr hf hk hops

/-- The same verdict as the strong probable prime condition: the stored word
    is 1 exactly when `x^q ≡ 1` or `x^(q·2^j) ≡ -1 (mod N)` for some `j < k`. -/
theorem millerrabin_strong_condition (m x rr f q : Limbs) (mp kk : U32) (n : Nat) (sl0 : Slots)
    (hinv : val m n * mp.toNat % 2^32 = 2^32 - 1)
    (h3 : 3 ≤ val m n) (hx : val x n < val m n)
    (hrr : val rr n = 2^(32*n) * 2^(32*n) % val m n) (hf : val f n = 2^(32*n) % val m n)
    (hk : 1 ≤ kk.toNat) (hops : 64 * n + kk.toNat < 2^32) :
    millerRabin (fun a b s d => montMulCore a b m mp n s d) x rr f q m kk n sl0 = 1 ↔
      (val x n ^ val q n % val m n = 1 ∨
        ∃ j, j < kk.toNat ∧ val x n ^ (val q n * 2^j) % val m n = val m n - 1) := by
  rw [millerRabin_kernel m x rr f q mp kk n sl0 hinv h3 hx hrr hf hk hops,
    ← mrRound_iff h3 _ _ _ hk]
  by_cases h : mrRound (val m n) (val x n) (val q n) kk.toNat = true
  · simp [h]
  · simp [h]

end Arith.Mont.Summary
