import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCommonDualPriceCap
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedDual
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedPrices

/-!
# Bounded supporting prices for the expanded market

The exact common-improvement dual can be selected with minimal good prices.
The resulting price cap survives the expenditure normalization and the
small-price cutoff used in restricted-HZ recovery.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The expanded table has an optimal normalized dual whose good prices
are bounded by every common upper bound on its welfare weights. -/
theorem exists_expandedCommonImprovementDual_priceBound
    {n k T d : ℕ} (hn : 0 < n) (hk : 0 < k)
    (u : Fin n → Fin n → ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x) :
    ∃ α ξ p s : Fin (expandedAgentCount n k T) → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport (expandedSquareValueExplicit (d := d) u)
        x α ξ p s ∧
      (∀ i, 0 ≤ s i) ∧
      (∑ i, s i) =
        commonGainSup (expandedSquareValueExplicit (d := d) u) x ∧
      (∀ g h,
        (∀ a, expandedSquareValueExplicit (d := d) u a g =
          expandedSquareValueExplicit (d := d) u a h) → p g = p h) ∧
      (∀ g,
        (∀ a, expandedSquareValueExplicit (d := d) u a g = 0) → p g = 0) ∧
      (∀ m, (∀ i, α i ≤ m) → ∀ g, p g ≤ m) := by
  have hA : 0 < expandedAgentCount n k T := by
    unfold expandedAgentCount
    have hcopy : 0 < 2 * k * n :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) hn
    omega
  have hw : ∀ i g : Fin (expandedAgentCount n k T),
      0 ≤ expandedSquareValueExplicit (n := n) (k := k) (T := T)
        (d := d) u i g ∧
      expandedSquareValueExplicit (n := n) (k := k) (T := T)
        (d := d) u i g ≤ 1 := by
    intro i g
    exact expandedValue_unitBounds u hsource _ _
  exact exists_commonImprovementDual_normalized_priceBound hA
    (expandedSquareValueExplicit (d := d) u) x hw hx

/-- After scaling prices by the largest expenditure, the designated
source price remains below `M` whenever the maximal welfare weight is
at most `M` times that expenditure. -/
theorem expandedSourceCutoffPrice_le_of_weightBound {n k T d : ℕ}
    (p α : Fin (expandedAgentCount n k T) → ℝ)
    (bmax M ρ : ℝ) (c₀ : Fin k)
    (hbmax : 0 < bmax) (hp : ∀ g, 0 ≤ p g)
    (hprice : ∀ m, (∀ i, α i ≤ m) → ∀ g, p g ≤ m)
    (hweights : ∀ i, α i ≤ M * bmax)
    (g : Fin n) :
    expandedSourceCutoffPrice (d := d)
      (fun h => p h / bmax) ρ c₀ g ≤ M := by
  have hpriceBound := hprice (M * bmax) hweights
    (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c₀))))
  have hnorm : p (expandedGoodCode n k T d
      (Sum.inl (Sum.inl (g, c₀)))) / bmax ≤ M :=
    (div_le_iff₀ hbmax).2 (by simpa [mul_comm] using hpriceBound)
  have hp0 : ∀ h, 0 ≤ p h / bmax :=
    fun h => div_nonneg (hp h) (le_of_lt hbmax)
  exact (priceAfterCutoff_bounds (fun h => p h / bmax) ρ hp0 _).2.trans hnorm

end FairDivision.FE.Hardness
