import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedColumns
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedBounds

/-!
# Supporting-price dual for the actual expanded market

This specializes the proved common-improvement dual to the explicit
three-population utility table. In particular, the universal goods
share one price and all balancing goods have price zero. The separate
computational rational-witness and polynomial-time claims remain open.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The actual expanded table satisfies the normalized common-improvement
dual, including its column-specific price conclusions. -/
theorem exists_expandedCommonImprovementDual_normalized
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
      (∀ g ∈ expandedUniversalSet n k T d,
        ∀ h ∈ expandedUniversalSet n k T d, p g = p h) ∧
      (∀ g ∈ expandedZeroSet n k T d, p g = 0) := by
  have hA : 0 < expandedAgentCount n k T := by
    unfold expandedAgentCount
    have hcopy : 0 < 2 * k * n :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) hn
    omega
  have hw : ∀ i g : Fin (expandedAgentCount n k T),
      0 ≤ expandedSquareValueExplicit (n := n) (k := k) (T := T) (d := d) u i g ∧
      expandedSquareValueExplicit (n := n) (k := k) (T := T) (d := d) u i g ≤ 1 := by
    intro i g
    exact expandedValue_unitBounds u hsource _ _
  obtain ⟨α, ξ, p, s, hα, hαsum, hξ, hp, hsupport,
    hsnonneg, hsum, hidentical, hzero⟩ :=
    exists_commonImprovementDual_normalized hA
      (expandedSquareValueExplicit (d := d) u) x hw hx
  obtain ⟨hU, hZ⟩ := expandedNormalizedPrices u p hidentical hzero
  exact ⟨α, ξ, p, s, hα, hαsum, hξ, hp, hsupport,
    hsnonneg, hsum, hU, hZ⟩

end FairDivision.FE.Hardness
