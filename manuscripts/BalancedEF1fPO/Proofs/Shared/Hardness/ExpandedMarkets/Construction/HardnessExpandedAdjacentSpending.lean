import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedStageIncrement
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessAdjacentPathSpending

/-!
# Spending control on the actual expanded-market path

The previous modules identify the exact changed-good mass. This file
applies the generic adjacent EF/dual spending theorem to every edge of
the manuscript's two interpolation stages.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The first-stage adjacent spending estimate in the actual expanded
matching market. -/
theorem expandedPath_firstStage_spendingStep {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (e αmax : ℝ)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (he : 0 ≤ e) (hαnonneg : ∀ i, 0 ≤ α i)
    (hαmax : ∀ i, α i ≤ αmax)
    (hT : 0 < T) (i : Fin n) (a : Fin k)
    (t : ℕ) (ht : t < T) :
    |matchingSpending p x (expandedPathAgentNat n k T i a (t + 1)) -
      matchingSpending p x (expandedPathAgentNat n k T i a t)| ≤
      αmax * (e + max
        ((1 / (T : ℝ)) *
          (bundleMass x (expandedOriginalGoodSet n k T d
            (sourceHighSet u i))
              (expandedPathAgentNat n k T i a (t + 1)) -
           bundleMass x (expandedOriginalGoodSet n k T d
            (sourceHighSet u i))
              (expandedPathAgentNat n k T i a t))) 0) +
      s (expandedPathAgentNat n k T i a t) +
      s (expandedPathAgentNat n k T i a (t + 1)) := by
  exact adjacentSpending_bound_of_rowIncrement
    (expandedSquareValueExplicit (d := d) u) x α ξ p s
    (fun j => bundleMass x (expandedOriginalGoodSet n k T d
      (sourceHighSet u i)) j)
    e (1 / (T : ℝ)) αmax hx hEF hsupport he hαnonneg hαmax
    (expandedPathAgentNat n k T i a t)
    (expandedPathAgentNat n k T i a (t + 1))
    (fun j => expandedPath_firstStage_increment u x hT i a t ht j)

/-- The second-stage adjacent spending estimate in the actual expanded
matching market. -/
theorem expandedPath_secondStage_spendingStep {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (e αmax : ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (he : 0 ≤ e) (hαnonneg : ∀ i, 0 ≤ α i)
    (hαmax : ∀ i, α i ≤ αmax)
    (hT : 0 < T) (i : Fin n) (a : Fin k)
    (t : ℕ) (htlower : T ≤ t) (htupper : t < 2 * T) :
    |matchingSpending p x (expandedPathAgentNat n k T i a (t + 1)) -
      matchingSpending p x (expandedPathAgentNat n k T i a t)| ≤
      αmax * (e + max
        ((1 / ((2 * T : ℕ) : ℝ)) *
          (bundleMass x (expandedOriginalGoodSet n k T d
            (sourceMiddleSet u i))
              (expandedPathAgentNat n k T i a (t + 1)) -
           bundleMass x (expandedOriginalGoodSet n k T d
            (sourceMiddleSet u i))
              (expandedPathAgentNat n k T i a t))) 0) +
      s (expandedPathAgentNat n k T i a t) +
      s (expandedPathAgentNat n k T i a (t + 1)) := by
  exact adjacentSpending_bound_of_rowIncrement
    (expandedSquareValueExplicit (d := d) u) x α ξ p s
    (fun j => bundleMass x (expandedOriginalGoodSet n k T d
      (sourceMiddleSet u i)) j)
    e (1 / ((2 * T : ℕ) : ℝ)) αmax hx hEF hsupport he hαnonneg hαmax
    (expandedPathAgentNat n k T i a t)
    (expandedPathAgentNat n k T i a (t + 1))
    (fun j => expandedPath_secondStage_increment u x hsource hT i a t
      htlower htupper j)

end FairDivision.FE.Hardness
