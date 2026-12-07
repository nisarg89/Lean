import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientScoreCompareRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxReplyDecision
import Lax109476Proofs.RamTrajectoryBounds
import Mathlib.Tactic

/-!
# Rational height of recipient scores decoded from the LP primal

The Lax LP represents every free comparison coordinate as the
difference of two nonnegative primal variables. Uniform height of the
primal entries therefore yields a uniform height for welfare weights,
anchored potentials, and all itemwise adjusted scores. This is the
algebraic bridge between a solver-output bit bound and the word caps
of the recipient arithmetic commands. Deriving the primal-entry bound
from the complete canonical reply is a separate serialization lemma.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.RationalArithmeticBounds

/-- Every recovered free comparison coordinate is a difference of
exactly two primal variables. -/
theorem comparisonLaxParsedPoint_height
    {n : ℕ} (anchor : Fin n)
    (x : Fin (comparisonLaxColumns n anchor) → ℚ)
    (T : ℕ)
    (hx : ∀ j, Height (x j) T)
    (col : ComparisonMarginColumn n anchor) :
    Height (comparisonLaxParsedPoint anchor x col)
      (2 * T * T) := by
  change Height
    (LaxFiniteLP.fromFin (comparisonLaxVarCode n anchor) x
        (.inl col) -
      LaxFiniteLP.fromFin (comparisonLaxVarCode n anchor) x
        (.inr col))
    (2 * T * T)
  exact height_sub _ _ T T
    (hx ((comparisonLaxVarCode n anchor) (.inl col)))
    (hx ((comparisonLaxVarCode n anchor) (.inr col)))

/-- Every welfare weight recovered from the primal has the same
uniform height cap. -/
theorem comparisonLaxParsedWeight_height
    {n : ℕ} (anchor : Fin n)
    (x : Fin (comparisonLaxColumns n anchor) → ℚ)
    (T : ℕ)
    (hx : ∀ j, Height (x j) T)
    (i : Fin n) :
    Height
      (comparisonMarginPoint
        (comparisonLaxParsedPoint anchor x) (.inl i))
      (2 * T * T) :=
  comparisonLaxParsedPoint_height anchor x T hx
    (.inl (.inl i))

/-- The omitted anchor potential is zero; every other potential is
one recovered free coordinate. -/
theorem comparisonLaxParsedPotential_height
    {n : ℕ} (anchor : Fin n)
    (x : Fin (comparisonLaxColumns n anchor) → ℚ)
    (T : ℕ) (hT : 1 ≤ T)
    (hx : ∀ j, Height (x j) T)
    (i : Fin n) :
    Height
      (comparisonPotential anchor
        (comparisonMarginPoint
          (comparisonLaxParsedPoint anchor x)) i)
      (2 * T * T) := by
  by_cases hi : i = anchor
  · simpa [comparisonPotential, hi] using
      height_mono 0 height_zero (by nlinarith : 1 ≤ 2 * T * T)
  · simpa [comparisonPotential, hi,
      comparisonMarginPoint] using
      comparisonLaxParsedPoint_height anchor x T hx
        (.inl (.inr ⟨i, hi⟩))

/-- With an input valuation height cap `M`, the exact scores used by
the recipient mask have a single explicit height cap. -/
theorem comparisonLaxParsedRecipientScore_height
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n)
    (x : Fin (comparisonLaxColumns n anchor) → ℚ)
    (T M : ℕ) (hT : 1 ≤ T)
    (hx : ∀ j, Height (x j) T)
    (hw : ∀ i g, Height (w i g) M)
    (g : Fin m) (i : Fin n) :
    Height
      (comparisonFaceAdjustedScore w
        (fun a => comparisonMarginPoint
          (comparisonLaxParsedPoint anchor x) (.inl a))
        (comparisonPotential anchor
          (comparisonMarginPoint
            (comparisonLaxParsedPoint anchor x))) g i)
      (2 * (2 * T * T * M) * (2 * T * T)) := by
  let P := 2 * T * T
  have hβ := comparisonLaxParsedWeight_height
    anchor x T hx i
  have hζ := comparisonLaxParsedPotential_height
    anchor x T hT hx i
  have hProduct := height_mul
    (comparisonMarginPoint
      (comparisonLaxParsedPoint anchor x) (.inl i))
    (w i g) P M hβ (hw i g)
  have hScore := height_sub
    ((comparisonMarginPoint
      (comparisonLaxParsedPoint anchor x) (.inl i)) *
        w i g)
    (comparisonPotential anchor
      (comparisonMarginPoint
        (comparisonLaxParsedPoint anchor x)) i)
    (P * M) P hProduct hζ
  simpa [comparisonFaceAdjustedScore, P,
    mul_assoc, mul_comm, mul_left_comm] using hScore

end FairDivision.FE
