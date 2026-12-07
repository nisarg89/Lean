import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessPriceThreshold
import Mathlib.Data.Rat.Cast.Order

/-! # The original rational price cutoff and its exact real interpretation -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The paper's price cutoff, performed with a rational comparison. -/
def priceAfterCutoffRat {A : ℕ}
    (p : Fin A → ℚ) (ρ : ℚ) (g : Fin A) : ℚ :=
  if p g ≤ ρ then 0 else p g

/-- Rational and real cutoff prices agree on rational input. -/
theorem priceAfterCutoffRat_cast {A : ℕ}
    (p : Fin A → ℚ) (ρ : ℚ) (g : Fin A) :
    (priceAfterCutoffRat p ρ g : ℝ) =
      priceAfterCutoff (fun h => (p h : ℝ)) (ρ : ℝ) g := by
  classical
  by_cases h : p g ≤ ρ
  · have hr : (p g : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast h
    simp [priceAfterCutoffRat, priceAfterCutoff, h, hr]
  · have hr : ¬ (p g : ℝ) ≤ (ρ : ℝ) := by
      intro hr
      apply h
      exact_mod_cast hr
    simp [priceAfterCutoffRat, priceAfterCutoff, h, hr]

end FairDivision.FE.Hardness
