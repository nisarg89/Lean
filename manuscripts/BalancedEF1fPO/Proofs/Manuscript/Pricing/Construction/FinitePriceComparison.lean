import BalancedEF1fPO.Proofs.Manuscript.Verification.Rational.FiniteCommonWitnessIntervals
import BalancedEF1fPO.Proofs.Manuscript.Verification.Rational.FiniteEndpointRemoval
import BalancedEF1fPO.Proofs.Manuscript.Verification.Rational.FiniteEdgeSlackComparison
import BalancedEF1fPO.Proofs.Manuscript.Verification.Rational.FiniteRowCharge

/-!
# The manuscript's `3δ` common-price comparison

All Section 4 witnesses share one dual price vector. Signed interlacing
gives a common interval for each agent. The own assigned-edge slack costs
at most `δ`; the remaining row-potential charge costs at most `2δ`.
Thus every weighted fairness residual is bounded by the common-price
difference plus `3δ`.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Finite-score witnesses obey the common `3δ` comparison whenever
their total primal-dual gaps are at most `δ` and their signed profiles
interlace as in Section 3. -/
theorem exists_common_finite_price_comparison_nonzero {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n ≠ 0)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (B : Fin n → BalancedAllocation n m)
    (hd : DualFeasible v α ξ p)
    (hα : ∀ i, 0 ≤ α i)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hGap : ∀ a : Fin n, balancedDualObjective ξ p -
      weightedWelfare v α (integralFractional (B a).1) ≤ δ)
    (hPos : ∀ a b i : Fin n, ∀ k < m / n,
      finitePrefixBest p (bundle (B a).1 i) (k + 2) -
          finitePrefixBest p (bundle (B a).1 i) (k + 1) ≤
        finitePrefixBest p (bundle (B b).1 i) (k + 1) -
          finitePrefixBest p (bundle (B b).1 i) k)
    (hNeg : ∀ a b i : Fin n, ∀ k < m / n,
      finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 2) -
          finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 1) ≤
        finitePrefixBest (fun g => -p g) (bundle (B a).1 i) (k + 1) -
          finitePrefixBest (fun g => -p g) (bundle (B a).1 i) k) :
    ∃ β : Fin n → ℝ, ∀ a i j : Fin n,
      α i * fairnessResidual hn hmn v (B a) i j ≤
        β j - β i + 3 * δ := by
  obtain ⟨β, hβ⟩ :=
    exists_common_finite_witness_price_intervals_nonzero
      hn hmn hmod v α ξ p B hd δ hGap hPos hNeg
  refine ⟨β, ?_⟩
  intro a i j
  obtain ⟨c, g, hc, hg, hL, hU, hcnone⟩ :=
    exists_finite_endpoint_removals_of_nonzero_remainder
      hn hmn hmod p δ ξ (B a) i j
  have hprice := weightedResidual_le_remainingPriceGap_with_slack
    hn hmn v α ξ p (B a) i j c g hc hg (hα i) hd δ (hGap a)
  have hrow : rowSlack (B a).1 ξ i ≤ δ :=
    (rowSlack_le_dual_gap v α ξ p (B a) hd i).trans (hGap a)
  have hcharge := remaining_card_row_charge_le_two_delta
    hmod (B a) ξ i j c g hc hg δ hδ hcnone hrow
  rw [hL, hU] at hprice
  have hLj : priceLowerEndpoint (m / n) p
      (bundle (B a).1 j) ≤ β j := (hβ a j).1
  have hUi : β i ≤ finitePriceUpperEndpoint
      (m / n) δ (ξ i) p (bundle (B a).1 i) := (hβ a i).2
  linarith

end FairDivision.FE
