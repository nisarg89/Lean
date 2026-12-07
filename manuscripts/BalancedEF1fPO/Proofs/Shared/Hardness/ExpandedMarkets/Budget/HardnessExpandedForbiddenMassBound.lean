import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedForbiddenMass

/-!
# Exported forbidden-mass bound

The expanded dual's total slack bounds all assignments deleted by the
source-market zero-value expenditure restriction. The manuscript's
slack choice makes their total mass smaller than one.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Under the manuscript's normalized slack budget, the total
forbidden expanded-market mass is at most `1/10000`. -/
theorem expandedForbiddenMass_le_small_of_slackBudget {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hx : IsMatchingFractional x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (hξ : ∀ i, 0 ≤ ξ i)
    (hσ : (∑ i : Fin (expandedAgentCount n k T), s i) ≤
      ρ / 10000) :
    expandedForbiddenMass (d := d) u x p ρ ≤ (1 / 10000 : ℝ) := by
  have hforbidden := expandedForbiddenMass_le_totalSlack
    u x α ξ p s ρ (le_of_lt hρ) hx hsupport hξ
  have hmul : ρ * expandedForbiddenMass (d := d) u x p ρ ≤
      ρ * (1 / 10000 : ℝ) := by
    calc
      _ ≤ ∑ i : Fin (expandedAgentCount n k T), s i := hforbidden
      _ ≤ ρ / 10000 := hσ
      _ = ρ * (1 / 10000 : ℝ) := by ring
  by_contra hnot
  have hlt : (1 / 10000 : ℝ) <
      expandedForbiddenMass (d := d) u x p ρ := lt_of_not_ge hnot
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left hlt hρ)

/-- The coarser bound used by the final source-recovery error budget. -/
theorem expandedForbiddenMass_le_one_of_slackBudget {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hx : IsMatchingFractional x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (hξ : ∀ i, 0 ≤ ξ i)
    (hσ : (∑ i : Fin (expandedAgentCount n k T), s i) ≤
      ρ / 10000) :
    expandedForbiddenMass (d := d) u x p ρ ≤ 1 := by
  have hsmall := expandedForbiddenMass_le_small_of_slackBudget
    u x α ξ p s ρ hρ hx hsupport hξ hσ
  linarith

end FairDivision.FE.Hardness
