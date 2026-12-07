import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessPriceArithmetic

/-!
# Universal-good price lower bound

The robust-hardness construction contains goods valued at one by every
agent. This module connects their supporting-price inequality to the
uniform utility gap established from source-group supply bounds.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Nonnegative prices and a feasible matching allocation give
nonnegative spending for every agent. -/
theorem matchingSpending_nonneg {A : ℕ}
    (p : Fin A → ℝ) (x : Fin A → Fin A → ℝ)
    (hp : ∀ g, 0 ≤ p g) (hx : IsMatchingFractional x)
    (i : Fin A) : 0 ≤ matchingSpending p x i := by
  unfold matchingSpending
  apply Finset.sum_nonneg
  intro g _
  exact mul_nonneg (hx.1 i g) (hp g)

/-- The manuscript's uniform utility gap strengthens the universal-good
price inequality to `δ αᵢ - sᵢ ≤ P - bᵢ`. -/
theorem universalGood_price_gap_delta {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (hα : ∀ i, 0 ≤ α i)
    (δ : ℝ) (hU : ∀ i, crossValue w x i i ≤ 1 - δ)
    (i g : Fin A) (hgood : w i g = 1) :
    δ * α i - s i ≤ p g - matchingSpending p x i := by
  have hgap := universalGood_price_gap w x α ξ p s hsupport i g hgood
  have hmul : 0 ≤ α i * ((1 - δ) - crossValue w x i i) :=
    mul_nonneg (hα i) (sub_nonneg.mpr (hU i))
  nlinarith

/-- At an agent of maximum welfare weight, a small slack makes the
universal-good price positive by a quantitative margin. -/
theorem universalGood_price_lower_half {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (hx : IsMatchingFractional x)
    (hp : ∀ g, 0 ≤ p g)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (hα : ∀ i, 0 ≤ α i)
    (δ αmax : ℝ)
    (hU : ∀ i, crossValue w x i i ≤ 1 - δ)
    (i g : Fin A) (hweight : α i = αmax)
    (hsmall : s i ≤ δ * αmax / 2)
    (hgood : w i g = 1) :
    δ * αmax / 2 ≤ p g := by
  have hgap := universalGood_price_gap_delta w x α ξ p s
    hsupport hα δ hU i g hgood
  have hb := matchingSpending_nonneg p x hp hx i
  rw [hweight] at hgap
  linarith

end FairDivision.FE.Hardness
