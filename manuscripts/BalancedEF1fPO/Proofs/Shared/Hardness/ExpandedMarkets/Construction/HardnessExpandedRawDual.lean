import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedDualPriceCap
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPositiveSpending
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedOriginalUtility

/-!
# Selecting the expanded dual from a robust fair allocation

This composes the source-class utility gap, exact optimal supporting-price
dual, and universal-good price argument. Its output has a positive largest
spending and exposes all data needed for the next scaling step.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- An approximately envy-free expanded allocation with small common gain
admits a minimal-price supporting dual and a positive expenditure scale.
The constants are those used before normalization in FE Section 4. -/
theorem exists_expandedRawDual_of_robust {n k T d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (hdiv : d ∣ k) (hT : 2 * T ≤ k)
    (u : Fin n → Fin n → ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hclasses : SourceClassCovered u)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (e c : ℝ)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (he0 : 0 ≤ e) (hesmall : e ≤ 1 / 1200)
    (hθsmall : (1 / (d : ℝ)) ≤ 1 / 1200)
    (hc : c ≤ (1 / 24 : ℝ) / 2)
    (hrobust : commonGainSup (expandedSquareValueExplicit (d := d) u) x ≤
      c / (expandedAgentCount n k T : ℝ)) :
    ∃ α ξ p s : Fin (expandedAgentCount n k T) → ℝ,
      ∃ bmax : ℝ,
      ∃ jmax imax : Fin (expandedAgentCount n k T),
        (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
        (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
        IsMatchingPriceSupport (expandedSquareValueExplicit (d := d) u)
          x α ξ p s ∧
        (∀ i, 0 ≤ s i) ∧
        (∑ i, s i) ≤ c / (expandedAgentCount n k T : ℝ) ∧
        (∀ g h,
          (∀ a, expandedSquareValueExplicit (d := d) u a g =
            expandedSquareValueExplicit (d := d) u a h) → p g = p h) ∧
        (∀ g,
          (∀ a, expandedSquareValueExplicit (d := d) u a g = 0) → p g = 0) ∧
        (∀ m, (∀ i, α i ≤ m) → ∀ g, p g ≤ m) ∧
        0 < bmax ∧
        (∀ i, matchingSpending p x i ≤ bmax) ∧
        matchingSpending p x jmax = bmax ∧
        (∀ i, α i ≤ α imax) ∧
        1 / (expandedAgentCount n k T : ℝ) ≤ α imax ∧
        (1 / 24 : ℝ) * (1 / (d : ℝ)) * α imax ≤ 6 * bmax := by
  have hA : 0 < expandedAgentCount n k T := by
    unfold expandedAgentCount
    have hcopy : 0 < 2 * k * n :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) hn
    omega
  have hAreal : (0 : ℝ) < expandedAgentCount n k T :=
    Nat.cast_pos.mpr hA
  have hθ0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hratio :
      (universalGoodCount n k d : ℝ) ≤
        (n * k : ℝ) * (1 / (d : ℝ)) := by
    rw [universalGoodCount_ratio n k d hd hdiv]
    have heq : (n * k : ℝ) / d =
        (n * k : ℝ) * (1 / (d : ℝ)) := by ring
    exact le_of_eq heq
  have hgap (a : Fin (expandedAgentCount n k T)) :
      crossValue (expandedSquareValueExplicit (d := d) u) x a a ≤
        1 - (1 / 24 : ℝ) :=
    expandedUtilityGap_of_sourceClasses u x e (1 / (d : ℝ))
      hx hEF hsource hn hk hθ0 he0 hratio hθsmall hesmall hclasses a
  obtain ⟨α, ξ, p, s, hα, hαsum, hξ, hp, hsupport,
      hsnonneg, hsum, hidentical, hzero, hpriceBound⟩ :=
    exists_expandedCommonImprovementDual_priceBound
      hn hk u hsource x hx
  have hS : (∑ i : Fin (expandedAgentCount n k T), s i) ≤
      c / (expandedAgentCount n k T : ℝ) := by
    rw [hsum]
    exact hrobust
  have hSsmall : (∑ i : Fin (expandedAgentCount n k T), s i) ≤
      (1 / 24 : ℝ) /
        (2 * (expandedAgentCount n k T : ℝ)) := by
    calc
      _ ≤ c / (expandedAgentCount n k T : ℝ) := hS
      _ ≤ ((1 / 24 : ℝ) / 2) /
          (expandedAgentCount n k T : ℝ) :=
        div_le_div_of_nonneg_right hc (le_of_lt hAreal)
      _ = (1 / 24 : ℝ) /
          (2 * (expandedAgentCount n k T : ℝ)) := by ring
  have hcommon := (expandedNormalizedPrices u p hidentical hzero).1
  obtain ⟨bmax, jmax, imax, hbmax, hbupper, hattain,
      himax, hrecip, hbound⟩ :=
    exists_expandedPositiveMaxSpending hn hk hd hdiv hT
      u x α ξ p s hx hα hαsum hp hsupport hsnonneg hcommon
      (1 / 24 : ℝ) (by norm_num) hgap hSsmall
  exact ⟨α, ξ, p, s, bmax, jmax, imax,
    hα, hαsum, hξ, hp, hsupport, hsnonneg, hS,
    hidentical, hzero, hpriceBound, hbmax, hbupper,
    hattain, himax, hrecip, hbound⟩

end FairDivision.FE.Hardness
