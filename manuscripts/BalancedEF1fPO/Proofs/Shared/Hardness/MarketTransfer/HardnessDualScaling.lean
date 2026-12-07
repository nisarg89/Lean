import FairDivision.Markets.HyllandZeckhauser.Support.HardnessCommonDualNormalized

/-!
# Rescaling a supporting-price witness

The manuscript divides all prices, welfare weights, row potentials and
slacks by the maximum spending. The following exact identities isolate
that algebra before the market-specific estimate that the divisor is
positive.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Scaling prices scales every matching-row expenditure. -/
theorem matchingSpending_div {A : ℕ}
    (p : Fin A → ℝ) (x : Fin A → Fin A → ℝ)
    (b : ℝ) (i : Fin A) :
    matchingSpending (fun g => p g / b) x i =
      matchingSpending p x i / b := by
  unfold matchingSpending
  calc
    (∑ g : Fin A, x i g * (p g / b)) =
        ∑ g : Fin A, (x i g * p g) / b := by
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = (∑ g : Fin A, x i g * p g) / b := by
      rw [Finset.sum_div]

/-- A positive common scale preserves dual feasibility and the exact
per-agent slack equations. -/
theorem matchingPriceSupport_div {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ) (b : ℝ) (hb : 0 < b)
    (hsupport : IsMatchingPriceSupport w x α ξ p s) :
    IsMatchingPriceSupport w x
      (fun i => α i / b) (fun i => ξ i / b)
      (fun g => p g / b) (fun i => s i / b) := by
  constructor
  · intro i g
    calc
      (α i / b) * w i g = (α i * w i g) / b := by ring
      _ ≤ (ξ i + p g) / b :=
        (div_le_div_iff_of_pos_right hb).2 (hsupport.1 i g)
      _ = ξ i / b + p g / b := by ring
  · intro i
    change s i / b = ξ i / b +
      matchingSpending (fun g => p g / b) x i -
      (α i / b) * crossValue w x i i
    rw [matchingSpending_div]
    rw [hsupport.2 i]
    ring

/-- Total supporting-price error has the same homogeneity. -/
theorem matchingSlackSum_div {A : ℕ}
    (s : Fin A → ℝ) (b : ℝ) :
    (∑ i : Fin A, s i / b) = (∑ i : Fin A, s i) / b := by
  rw [Finset.sum_div]

end FairDivision.FE.Hardness
