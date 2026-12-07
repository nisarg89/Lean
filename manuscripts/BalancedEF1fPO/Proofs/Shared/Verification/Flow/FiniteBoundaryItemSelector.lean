import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FiniteBoundaryItemMargin
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryLabelSelector

/-!
# The manuscript's H/K support guarantee for the deterministic label

The existing first-minimum selector is reused unchanged. This module
supplies its sharper boundary proof from per-item valuations and balanced
bundle size. It remains conditional on the score-maximizing witness and
price bounds, which the effective Section 4 oracle must construct.

-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The deterministic first-minimum shifted-divergence label lies in the
simplex support under the manuscript's item-wise H/K margin. -/
theorem finiteShiftedLabel_support_item {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (V ρ γ ε δ : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ a g, |v a g| ≤ V)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hρUpper : (n : ℝ) * ρ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n))
    (p : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M)
    (hscore : IsScoreMax v (simplexWeights ρ w) p ε A.1)
    (hmargin :
      ((n - 1 : ℕ) : ℝ) *
          (ε * pricePrefixBound n m M +
            ρ * (2 * (((m / n : ℕ) : ℝ) + 1) * V)) + 4 * δ <
        γ * (1 / (n : ℝ) - ρ) -
          ρ * (2 * (((m / n : ℕ) : ℝ) + 2) * V)) :
    w.1 (finiteShiftedLabel hn hmn v ρ γ δ w A) ≠ 0 := by
  exact minimum_shifted_divergence_has_support_item
    hn hmn v V ρ γ ε δ hV hitem hρ hγ hρUpper hε hδ
    A w p M hM hp hscore hmargin
    (finiteShiftedLabel hn hmn v ρ γ δ w A)
    (finiteShiftedLabel_min hn hmn v ρ γ δ w A)

/-- Cast the manuscript's rational H/K budget to the exact real margin
needed by the per-item finite-flow argument. -/
theorem membershipLabel_item_margin_from_rational_data {n m D : ℕ}
    (hn : 0 < n) (hD : 0 < D)
    (M : ℝ) (H K V CΦ ε : ℚ)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hprefix : ε * CΦ ≤
      membershipDelta n D (membershipRho n H K) / 2)
    (hHcast : (H : ℝ) =
      2 * (((m / n : ℕ) : ℝ) + 2) * (V : ℝ))
    (hKcast : (K : ℝ) =
      2 * (((m / n : ℕ) : ℝ) + 1) * (V : ℝ))
    (hCcast : pricePrefixBound n m M = (CΦ : ℝ)) :
    ((n - 1 : ℕ) : ℝ) *
        ((ε : ℝ) * pricePrefixBound n m M +
          (membershipRho n H K : ℝ) *
            (2 * (((m / n : ℕ) : ℝ) + 1) * (V : ℝ))) +
      4 * (membershipDelta n D (membershipRho n H K) : ℝ) <
    (membershipGamma : ℝ) *
        (1 / (n : ℝ) - (membershipRho n H K : ℝ)) -
      (membershipRho n H K : ℝ) *
        (2 * (((m / n : ℕ) : ℝ) + 2) * (V : ℝ)) := by
  have hq := membership_item_shifted_boundary_margin
    n D H K CΦ ε hn hD hH hK hprefix
  have hr := (Rat.cast_lt (K := ℝ)).2 hq
  rw [hCcast, ← hHcast, ← hKcast]
  simpa using hr

end FairDivision.FE
