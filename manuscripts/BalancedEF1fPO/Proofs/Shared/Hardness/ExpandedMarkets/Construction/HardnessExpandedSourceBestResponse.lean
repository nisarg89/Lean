import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceBundleTest
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedAverageUtility
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceBestResponseAggregation
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceUtilityCorrection

/-!
# Approximate source best response from the expanded market

A source budget bundle lifts to one copy of each original good and is
tested by the expanded dual. Averaging over original-agent copies,
removing at most `θ+e` universal-good value, and correcting the source
row within `L¹` distance yields the restricted-HZ utility inequality.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The manuscript's mathematical restricted-HZ utility recovery,
conditional only on the already named expanded-market bounds and the
completed source matrix's quantitative transport properties. -/
theorem expandedRecoveredSource_bestResponse {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (ρ σ θ e L ζ : ℝ) (c₀ : Fin k)
    (Yfull Z : Fin n → Fin n → ℝ)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (hu0 : ∀ i g, 0 ≤ u i g) (hu1 : ∀ i g, u i g ≤ 1)
    (hx0 : ∀ a g, 0 ≤ x a g)
    (hk : 0 < k)
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 100)
    (hσ : 0 ≤ σ) (hσsmall : σ ≤ ρ / 10000)
    (hweight : ∀ i : Fin n, ∀ a : Fin k,
      1 - 2 * ρ ≤
        α (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))))
    (hspend : ∀ i : Fin n, ∀ a : Fin k,
      1 - ρ ≤ matchingSpending p x
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))))
    (hslack : ∀ i : Fin n, ∀ a : Fin k,
      s (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) ≤ σ)
    (hUniversal : ∀ i : Fin n, ∀ a : Fin k,
      bundleMass x (expandedUniversalSet n k T d)
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) ≤ θ + e)
    (hmono : ∀ i g,
      expandedRetainedSourceMass (d := d) u
        (expandedSourceCutoffPrice (d := d) p ρ c₀) x i g ≤
        Yfull i g)
    (hL1 : (∑ i : Fin n, ∑ g : Fin n,
      |Z i g - Yfull i g|) ≤ L)
    (herror : 5 * ρ + θ + e + L ≤ ζ) :
    IsHZApproxBestResponse ζ u Z
      (expandedSourceCutoffPrice (d := d) p ρ c₀) := by
  let q : Fin n → ℝ := expandedSourceCutoffPrice (d := d) p ρ c₀
  let Y : Fin n → Fin n → ℝ :=
    expandedRetainedSourceMass (d := d) u q x
  let U : Fin n → Fin k → ℝ := fun i a =>
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
  apply sourceBestResponse_of_copyBounds u Y Z q U ρ θ e L ζ hk
  · intro i a y hy
    have hbudget :
        (∑ g : Fin n, y g * q g) ≤ 1 := by
      calc
        _ = ∑ g : Fin n, q g * y g := by
          apply Finset.sum_congr rfl
          intro g _
          ring
        _ ≤ 1 := hy.2.2
    exact le_of_lt (expandedSourceBundle_budgetUtility_lt_fiveRho
      u x α ξ p s ρ σ c₀ y hsupport hy.1 hy.2.1 hbudget
      hρ hρsmall hσ hσsmall i a (hweight i a)
      (hspend i a) (hslack i a))
  · intro i
    exact expandedOriginalCopy_averageUtility_le_retained
      u x q θ e hu0 hx0 hk i (hUniversal i)
  · intro i
    exact sourceUtility_retained_le_corrected_add_L1
      u Y Yfull Z L hu0 hu1 hmono hL1 i
  · exact herror

end FairDivision.FE.Hardness
