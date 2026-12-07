import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordPad
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellWordDecodeInverse

/-!
# Binary dimension tag for nested Kuhn states

The positive face dimension is carried by the zero-based `Fin n` index.
This is a fixed-width binary field of `Nat.size n` bits. Malformed tags
outside `Fin n` are rejected; an encoded tag decodes to its original index.
The source flag and full nested-state payload are added separately.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The binary field for a nested face's zero-based dimension index. -/
def kuhnNestedDimensionBits {n : ℕ} (j : Fin n) : EOLWord (Nat.size n) :=
  fun i =>
    (BitVec.ofNatLT j.val (Nat.lt_trans j.isLt (Nat.lt_size_self n))).getLsb i

/-- Reject a binary dimension tag whose decoded value is outside `Fin n`. -/
def kuhnNestedDimensionFromBits? {n : ℕ}
    (w : EOLWord (Nat.size n)) : Option (Fin n) :=
  if h : (bitVecOfFn w).toNat < n then
    some ⟨(bitVecOfFn w).toNat, h⟩
  else none

/-- Reconstructing a Boolean field from the least-significant bits of a
bit vector gives the same bit vector. -/
theorem bitVecOfFn_getLsb_roundtrip {w : ℕ} (v : BitVec w) :
    bitVecOfFn (fun i => v.getLsb i) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let i : Fin w := ⟨k, hk⟩
  simpa only [BitVec.getLsb, BitVec.getLsbD] using
    (bitVecOfFn_getLsb (fun i : Fin w => v.getLsb i) i)

/-- Every valid nested face index survives binary encoding and decoding. -/
theorem kuhnNestedDimensionFromBits?_encode {n : ℕ} (j : Fin n) :
    kuhnNestedDimensionFromBits? (kuhnNestedDimensionBits j) = some j := by
  have hv : bitVecOfFn (kuhnNestedDimensionBits j) =
      BitVec.ofNatLT j.val (Nat.lt_trans j.isLt (Nat.lt_size_self n)) := by
    exact bitVecOfFn_getLsb_roundtrip _
  unfold kuhnNestedDimensionFromBits?
  rw [hv]
  simp [kuhnNestedDimensionBits]

end FairDivision.FE
