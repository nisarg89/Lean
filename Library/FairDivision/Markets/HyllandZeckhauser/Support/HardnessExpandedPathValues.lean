import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedPath
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedColumns
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedSourceGroups

/-!
# Valuations along the actual interpolation path

These equations identify the explicit path's starting reference row,
its interpolation rows, and its original-copy endpoint on each copied
source good. They are the first bridge from the market construction to
the generic adjacent-spending estimates.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- At the path's reference endpoint, every original good has value zero. -/
theorem expandedPath_originalGood_zero {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i h : Fin n) (a c : Fin k) :
    expandedSquareValueExplicit (d := d) u
      (expandedPathAgentNat n k T i a 0)
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (h, c)))) = 0 := by
  rw [expandedPathAgentNat_zero]
  simp [expandedSquareValueExplicit, expandedValue]

/-- At the original-copy endpoint, every original good retains the
source valuation. -/
theorem expandedPath_originalGood_end {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (hT : 0 < T) (i h : Fin n) (a c : Fin k) :
    expandedSquareValueExplicit (d := d) u
      (expandedPathAgentNat n k T i a (2 * T))
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (h, c)))) = u i h := by
  rw [expandedPathAgentNat_end n k T hT]
  exact expandedSquareValueExplicit_original u i h a c

/-- At a strict interior index, the original-good value is precisely
the manuscript's interpolating value with index `t-1`. -/
theorem expandedPath_originalGood_interior {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i h : Fin n) (a c : Fin k)
    (t : ℕ) (ht0 : 0 < t) (htend : t < 2 * T) :
    expandedSquareValueExplicit (d := d) u
      (expandedPathAgentNat n k T i a t)
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (h, c)))) =
        interpolationValue T ⟨t - 1, by omega⟩ (u i h) := by
  rw [expandedPathAgentNat_interior n k T i a t ht0 htend]
  simp [expandedSquareValueExplicit, expandedValue]

/-- Every universal good stays at value one along the whole path. -/
theorem expandedPath_universalValue {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i : Fin n) (a : Fin k) (t : ℕ)
    (g : Fin (universalGoodCount n k d)) :
    expandedSquareValueExplicit (d := d) u
      (expandedPathAgentNat n k T i a t)
      (expandedGoodCode n k T d (Sum.inl (Sum.inr g))) = 1 := by
  exact expandedUniversal_value_one (n := n) (k := k) (T := T) (d := d) u _ g

/-- Every balancing good stays at value zero along the whole path. -/
theorem expandedPath_zeroValue {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i : Fin n) (a : Fin k) (t : ℕ)
    (g : Fin (zeroGoodCount n k T d)) :
    expandedSquareValueExplicit (d := d) u
      (expandedPathAgentNat n k T i a t)
      (expandedGoodCode n k T d (Sum.inr g)) = 0 := by
  exact expandedZero_value_zero (n := n) (k := k) (T := T) (d := d) u _ g

end FairDivision.FE.Hardness
