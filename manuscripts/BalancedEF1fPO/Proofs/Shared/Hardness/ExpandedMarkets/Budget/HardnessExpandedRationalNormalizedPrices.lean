import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalRawDual
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalRecoveryFormulas
import Mathlib.Tactic

/-!
# Rational expenditure normalization and source cutoff

The copied-market dual prices and largest expenditure are rational.
Dividing by that positive expenditure and applying the paper's cutoff
therefore gives exact rational source prices.  The unit-value price cap
provides the source-price bound needed by the two-LP recovery.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Positive rational prices remain nonnegative after the cutoff. -/
theorem priceAfterCutoffRat_nonneg {A : ℕ}
    (p : Fin A → ℚ) (ρ : ℚ)
    (hp : ∀ g, 0 ≤ p g) (g : Fin A) :
    0 ≤ priceAfterCutoffRat p ρ g := by
  by_cases h : p g ≤ ρ
  · simp [priceAfterCutoffRat, h]
  · simpa [priceAfterCutoffRat, h] using hp g

/-- The cutoff never raises a nonnegative rational price. -/
theorem priceAfterCutoffRat_le {A : ℕ}
    (p : Fin A → ℚ) (ρ : ℚ)
    (hp : ∀ g, 0 ≤ p g) (g : Fin A) :
    priceAfterCutoffRat p ρ g ≤ p g := by
  by_cases h : p g ≤ ρ
  · simpa [priceAfterCutoffRat, h] using hp g
  · simp [priceAfterCutoffRat, h]

/-- Normalize the exact copied-market price vector by its positive
largest expenditure. -/
def normalizedPriceRat {A : ℕ}
    (p : Fin A → ℚ) (bmax : ℚ) (g : Fin A) : ℚ :=
  p g / bmax

/-- The source-good cutoff of a normalized rational price vector is
bounded by the rational weight-to-expenditure factor. -/
theorem expandedSourceCutoffPriceRat_le_weightBound
    {n k T d : ℕ}
    (p α : Fin (expandedAgentCount n k T) → ℚ)
    (bmax M ρ : ℚ) (c₀ : Fin k)
    (hbmax : 0 < bmax)
    (hp : ∀ g, 0 ≤ p g)
    (hprice : ∀ m : ℚ,
      (∀ i, α i ≤ m) → ∀ g, p g ≤ m)
    (hweights : ∀ i, α i ≤ M * bmax)
    (g : Fin n) :
    0 ≤ expandedSourceCutoffPriceRat (d := d)
      (normalizedPriceRat p bmax) ρ c₀ g ∧
    expandedSourceCutoffPriceRat (d := d)
      (normalizedPriceRat p bmax) ρ c₀ g ≤ M := by
  let h := expandedGoodCode n k T d
    (Sum.inl (Sum.inl (g, c₀)))
  have hnorm0 : ∀ j,
      0 ≤ normalizedPriceRat p bmax j := by
    intro j
    exact div_nonneg (hp j) (le_of_lt hbmax)
  have hpriceBound : p h ≤ M * bmax :=
    hprice (M * bmax) hweights h
  have hnorm : normalizedPriceRat p bmax h ≤ M :=
    (div_le_iff₀ hbmax).2
      (by simpa [normalizedPriceRat, mul_comm] using hpriceBound)
  exact ⟨priceAfterCutoffRat_nonneg
      (normalizedPriceRat p bmax) ρ hnorm0 h,
    (priceAfterCutoffRat_le
      (normalizedPriceRat p bmax) ρ hnorm0 h).trans hnorm⟩

/-- The normalized rational price has the manuscript's real value. -/
theorem normalizedPriceRat_cast {A : ℕ}
    (p : Fin A → ℚ) (bmax : ℚ)
    (g : Fin A) :
    (normalizedPriceRat p bmax g : ℝ) =
      (p g : ℝ) / (bmax : ℝ) := by
  simp [normalizedPriceRat]

/-- Scaling rational prices by a common denominator preserves equal
copied-good prices. -/
theorem normalizedPriceRat_columns {A : ℕ}
    (p : Fin A → ℚ) (bmax : ℚ)
    (g h : Fin A) (hgh : p g = p h) :
    normalizedPriceRat p bmax g =
      normalizedPriceRat p bmax h := by
  simp [normalizedPriceRat, hgh]

end FairDivision.FE.Hardness
