import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPrefixSpending
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPrefixSlack
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedStageSpending

/-!
# Spending from a reference row to any vertex of its interpolation path

This includes all intermediate agents, not just the original-copy
endpoint. The first and second stage slack sums partition the actual
prefix, so the final error remains one `2S` term.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Any expanded interpolation-path vertex is close in spending to its
added reference agent, with the manuscript's full two-stage coefficient
and only one global dual-slack allowance. -/
theorem expandedPath_partial_spendingGlobal {n k T d : ℕ}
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
    (hαmax : ∀ i, α i ≤ αmax) (hα : 0 ≤ αmax)
    (hT : 0 < T) (i : Fin n) (a : Fin k) (t : ℕ)
    (ht : t ≤ 2 * T) :
    |matchingSpending p x (expandedPathAgentNat n k T i a t) -
      matchingSpending p x (expandedPathAgentNat n k T i a 0)| ≤
      αmax * (1 / (T : ℝ) + 1 / ((2 * T : ℕ) : ℝ) +
        6 * (T : ℝ) * e) +
        2 * (∑ j : Fin (expandedAgentCount n k T), s j) := by
  have hs : ∀ j, 0 ≤ s j := matchingPriceSupport_slack_nonneg
    (expandedSquareValueExplicit (d := d) u) x α ξ p s hx hsupport
  by_cases htfirst : t ≤ T
  · have hbound := expandedPath_firstStage_prefixSpending u x α ξ p s
      e αmax (∑ j : Fin (expandedAgentCount n k T), s j)
      hx hEF hsupport he hαnonneg hαmax hα hT i a t htfirst
      (expandedPath_prefix_slacks_le_total s hs hT i a t (by omega))
    have hTreal : (0 : ℝ) < T := by exact_mod_cast hT
    have hsecondNonneg :
        0 ≤ αmax * (1 / ((2 * T : ℕ) : ℝ) +
          3 * (T : ℝ) * e) := by
      apply mul_nonneg hα
      positivity
    nlinarith
  · let m := t - T
    have hm : m ≤ T := by dsimp [m]; omega
    have hteq : t = T + m := by dsimp [m]; omega
    let path := expandedPathAgentNat n k T i a
    let edgeSlack : ℕ → ℝ := fun r => s (path r) + s (path (r + 1))
    let firstSlack : ℝ := ∑ r ∈ Finset.range T, edgeSlack r
    let secondSlack : ℝ := ∑ r ∈ Finset.range m, edgeSlack (T + r)
    let b := fun r : ℕ => matchingSpending p x (path r)
    have hfirst := expandedPath_firstStage_spendingBound u x α ξ p s
      e αmax (firstSlack / 2) hx hEF hsupport he hαnonneg hαmax
      hα hT i a (by dsimp [firstSlack, edgeSlack, path]; nlinarith)
    have hsecond := expandedPath_secondStage_prefixSpending u x
      α ξ p s e αmax (secondSlack / 2) hsource hx hEF hsupport
      he hαnonneg hαmax hα hT i a m hm
      (by dsimp [secondSlack, edgeSlack, path]
          simp only [Nat.add_assoc]
          nlinarith)
    have hsplit : firstSlack + secondSlack =
        ∑ r ∈ Finset.range t, edgeSlack r := by
      rw [hteq]
      dsimp [firstSlack, secondSlack]
      exact (Finset.sum_range_add edgeSlack T m).symm
    have hglobal : firstSlack + secondSlack ≤
        2 * (∑ j : Fin (expandedAgentCount n k T), s j) := by
      rw [hsplit]
      exact expandedPath_prefix_slacks_le_total s hs hT i a t ht
    have htriangle : |b t - b 0| ≤
        |b t - b T| + |b T - b 0| := abs_sub_le _ _ _
    rw [hteq] at htriangle ⊢
    change |b (T + m) - b 0| ≤ _
    calc
      _ ≤ |b (T + m) - b T| + |b T - b 0| := htriangle
      _ ≤ (αmax * (1 / ((2 * T : ℕ) : ℝ) +
          3 * (T : ℝ) * e) + 2 * (secondSlack / 2)) +
          (αmax * (1 / (T : ℝ) + 3 * (T : ℝ) * e) +
          2 * (firstSlack / 2)) := add_le_add hsecond hfirst
      _ ≤ _ := by linarith

end FairDivision.FE.Hardness
