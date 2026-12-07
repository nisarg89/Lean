import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedWeightedProjection
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedCost
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedInterpolationCost
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRetainedPrice
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyPriceCore

/-!
# Expenditure of the retained source projection

The `k` original copies of a source agent each spend at most one.
The at most `2T-1` interpolation rows charged to that source agent
contribute at most `M` each. Dividing by `k` gives the manuscript's
retained source-row budget before column fill and row correction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The raw source projection has at most its original-copy spending
plus the bounded interpolation contribution. -/
theorem expandedProjectedSourceMass_price_le {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (ρ M : ℝ) (c₀ : Fin k)
    (hx : IsMatchingFractional x)
    (hp0 : ∀ h, 0 ≤ p h)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (hqM : ∀ g,
      expandedSourceCutoffPrice (d := d) p ρ c₀ g ≤ M)
    (hM : 0 ≤ M)
    (i : Fin n)
    (hspend : ∀ a : Fin k,
      matchingSpending p x
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) ≤ 1)
    (hk : 0 < k) :
    (∑ g : Fin n,
      expandedSourceCutoffPrice (d := d) p ρ c₀ g *
        expandedProjectedSourceMass (d := d) x i g) ≤
      ((k : ℝ) + ((2 * T - 1 : ℕ) : ℝ) * M) / k := by
  apply CopyProjection.projected_price_le
    (fun i a g c => x (expandedAgentCode n k T (.inl (.inl (i, a))))
      (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun i t g c => x (expandedAgentCode n k T (.inr (i, t)))
      (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (expandedSourceCutoffPrice (d := d) p ρ c₀) M i hk
  · intro a
    have hCost := (expandedOriginalCopy_sourceCost_le_spending u x p ρ c₀
      hp0 hx.1 hidentical i a).trans (hspend a)
    simpa only [mul_comm] using hCost
  · intro t
    simpa only [mul_comm] using
      expandedInterpolation_sourceCost_le (d := d) x
        (expandedSourceCutoffPrice (d := d) p ρ c₀) M hx hqM hM i t

/-- Deleting forbidden pairs can only lower the same source-row
expenditure. -/
theorem expandedRetainedSourceMass_price_le {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (ρ M : ℝ) (c₀ : Fin k)
    (hx : IsMatchingFractional x)
    (hp0 : ∀ h, 0 ≤ p h)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (hqM : ∀ g,
      expandedSourceCutoffPrice (d := d) p ρ c₀ g ≤ M)
    (hM : 0 ≤ M)
    (i : Fin n)
    (hspend : ∀ a : Fin k,
      matchingSpending p x
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) ≤ 1)
    (hk : 0 < k) :
    (∑ g : Fin n,
      expandedSourceCutoffPrice (d := d) p ρ c₀ g *
        expandedRetainedSourceMass (d := d) u
          (expandedSourceCutoffPrice (d := d) p ρ c₀) x i g) ≤
      ((k : ℝ) + ((2 * T - 1 : ℕ) : ℝ) * M) / k := by
  let q : Fin n → ℝ := expandedSourceCutoffPrice (d := d) p ρ c₀
  have hq0 : ∀ g, 0 ≤ q g :=
    fun g => expandedSourceCutoffPrice_nonneg p ρ hp0 c₀ g
  exact (expandedRetainedSourceMass_price_le_projected u q x hx.1 hq0 i).trans
    (expandedProjectedSourceMass_price_le u x p ρ M c₀ hx hp0
      hidentical hqM hM i hspend hk)

end FairDivision.FE.Hardness
