import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxPrimalRecipientHeight
import Lax109476Proofs.WordDecoding
import Mathlib.Tactic

/-!
# From canonical primal-vector bits to recipient arithmetic height

The accepted LP reply contains a contiguous canonical encoding of the
rational primal vector. Every coordinate's rational encoding is a block
of that vector, so its height is at most `2^S` when the vector's binary
length is at most `S`. The split-coordinate and adjusted-score height
bounds then follow from the local arithmetic lemmas. A bound on `S`
from the full solver's output-size polynomial is handled by the
canonical-reply-size module.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.RationalArithmeticBounds

private theorem bitSize_append (xs ys : List ℕ) :
    bitSize (xs ++ ys) = bitSize xs + bitSize ys := by
  simp [bitSize, encode, List.flatMap_append]

/-- Every block in a flat concatenation is no longer in bits than the
whole concatenation. -/
theorem bitSize_component_le_flatMap
    {α : Type*} (xs : List α) (f : α → List ℕ)
    (a : α) (ha : a ∈ xs) :
    bitSize (f a) ≤ bitSize (xs.flatMap f) := by
  induction xs with
  | nil => simp at ha
  | cons head tail ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | htail
      · simp [List.flatMap_cons, bitSize_append]
      · have hRest := ih htail
        simp only [List.flatMap_cons, bitSize_append]
        omega

/-- One rational coordinate's canonical encoding is bounded by the
binary size of its full primal vector. -/
theorem encodeRational_bitSize_le_encodeVector
    {d : ℕ} (x : Fin d → ℚ) (j : Fin d) :
    bitSize (encodeRational (x j)) ≤
      bitSize (encodeVector x) := by
  have hmem : x j ∈ List.ofFn x :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  simpa [encodeVector] using
    bitSize_component_le_flatMap
      (List.ofFn x) encodeRational (x j) hmem

/-- A vector bit bound gives a uniform exponential numeric height cap
on every exact rational primal coordinate. -/
theorem primalHeight_of_encodeVector_bits
    {d : ℕ} (x : Fin d → ℚ) (S : ℕ)
    (hBits : bitSize (encodeVector x) ≤ S) :
    ∀ j, Height (x j) (2 ^ S) := by
  intro j
  exact Lax109476Proofs.RamTrajectoryBounds.height_of_encoding
    (x j) S
    ((encodeRational_bitSize_le_encodeVector x j).trans hBits)

/-- The free comparison-face point decoded from the vector has
coordinate height at most two products of the vector height. -/
theorem comparisonLaxParsedPoint_height_of_vectorBits
    {n : ℕ} (anchor : Fin n)
    (x : Fin (comparisonLaxColumns n anchor) → ℚ)
    (S : ℕ)
    (hBits : bitSize (encodeVector x) ≤ S)
    (col : ComparisonMarginColumn n anchor) :
    Height (comparisonLaxParsedPoint anchor x col)
      (2 * (2 ^ S) * (2 ^ S)) := by
  exact comparisonLaxParsedPoint_height anchor x
    (2 ^ S) (primalHeight_of_encodeVector_bits x S hBits) col

/-- An explicit word-height envelope for every recipient score
formed from a canonical accepted primal vector. -/
theorem comparisonLaxParsedRecipientScore_height_of_vectorBits
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n)
    (x : Fin (comparisonLaxColumns n anchor) → ℚ)
    (S M : ℕ)
    (hBits : bitSize (encodeVector x) ≤ S)
    (hw : ∀ i g, Height (w i g) M)
    (g : Fin m) (i : Fin n) :
    Height
      (comparisonFaceAdjustedScore w
        (fun a => comparisonMarginPoint
          (comparisonLaxParsedPoint anchor x) (.inl a))
        (comparisonPotential anchor
          (comparisonMarginPoint
            (comparisonLaxParsedPoint anchor x))) g i)
      (2 * (2 * (2 ^ S) * (2 ^ S) * M) *
        (2 * (2 ^ S) * (2 ^ S))) := by
  exact comparisonLaxParsedRecipientScore_height
    w anchor x (2 ^ S) M (Nat.one_le_pow S 2 (by decide))
    (primalHeight_of_encodeVector_bits x S hBits)
    hw g i

end FairDivision.FE
