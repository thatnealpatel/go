import Proofs.PtxProof

/-! The amd64 `math/big` adapter splits four 64-bit Words, and joins nine result
limbs into five Words. Model the shifts, truncations, and ORs in that arithmetic
interface. This does not model host memory, the Go implementation, or the driver. -/
namespace PtxProof.Amd64

abbrev HostWord := BitVec 64

private def split (x : Nat → HostWord) (i : Nat) : Word :=
  if i % 2 = 0 then (x (i / 2)).setWidth 32 else ((x (i / 2)) >>> (32 : Nat)).setWidth 32

private def join (lo hi : Word) : HostWord :=
  lo.setWidth 64 ||| ((hi.setWidth 64) <<< (32 : Nat))

private theorem join_value (lo hi : Word) :
    (join lo hi).toNat = lo.toNat + radix * hi.toNat := by
  have h : join lo hi = hi ++ lo := by
    simpa only [join, BitVec.or_comm (lo.setWidth 64), BitVec.setWidth_eq] using
      (BitVec.setWidth_append_eq_shiftLeft_setWidth_or (b := hi) (b' := lo) (w'' := 64)).symm
  rw [h, BitVec.toNat_append_eq_mul_add, radix]; omega

private theorem split_value (w : HostWord) :
    (w.setWidth 32).toNat + radix * ((w >>> (32 : Nat)).setWidth 32).toNat = w.toNat := by
  have bound := w.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, radix]
  omega

/-- Only the first `n` little-endian host Words are significant. -/
def value (x : Nat → HostWord) : Nat → Nat
  | 0 => 0
  | n+1 => value x n + (2^64)^n * (x n).toNat

def inputLimbs (x : Nat → HostWord) : Limbs := split x

private theorem input_value (x : Nat → HostWord) : inputValue (inputLimbs x) 8 = value x 4 := by
  have h0 := split_value (x 0); have h1 := split_value (x 1)
  have h2 := split_value (x 2); have h3 := split_value (x 3)
  simp +decide only [inputValue, value, inputLimbs, split, Nat.reduceDiv,
    ↓reduceIte, Nat.reducePow, radix] at *
  omega

/-- Four joined pairs followed by the zero-extended carry word. -/
def outputWords (m : Memory) (z : Address) (i : Nat) : HostWord :=
  if i < 4 then join (m (limbAddr z (2*i))) (m (limbAddr z (2*i+1)))
  else (m (limbAddr z 8)).setWidth 64

private theorem output_value (m : Memory) (z : Address) :
    value (outputWords m z) 5 = decode (readWords m z 9) := by
  simp only [value, outputWords, Nat.reduceLT, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd,
    join_value, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), readWords,
    List.nil_append, List.cons_append, decode, radix, Nat.reducePow]
  omega

/-- The decoded five-Word host result is the exact mathematical sum of the
original four-Word magnitudes, for every valid initialized device layout. -/
theorem add256_value (p : Params) (s : State) (x y : Nat → HostWord)
    (layout : ValidLayout p 8) (active : s.halted = false)
    (init : Initialized p 8 s (inputLimbs x) (inputLimbs y)) :
    value (outputWords (run p s (lower 8)).mem (p .z)) 5 = value x 4 + value y 4 := by
  rw [output_value, lowering_packed_value (by decide) (by decide) layout active,
      ← inputValue_eq_decode init.1, ← inputValue_eq_decode init.2, input_value, input_value]

end PtxProof.Amd64
