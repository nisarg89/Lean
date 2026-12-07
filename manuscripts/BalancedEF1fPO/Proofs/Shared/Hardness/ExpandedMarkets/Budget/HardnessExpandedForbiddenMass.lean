import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessForbiddenMass
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCoding
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessPriceThreshold

/-!
# Forbidden original-good mass in the expanded market

An assignment is deleted when it concerns an original-good copy,
its recipient values it at zero, and its thresholded price remains
positive. Every such unit contributes at least `ρ` to the supporting
price slack, so the total deleted mass is controlled by the common
improvement error.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The original-good copies removed during restricted-HZ recovery. -/
def IsExpandedForbiddenAssignment {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (ρ : ℝ)
    (i g : Fin (expandedAgentCount n k T)) : Prop :=
  (∃ h : Fin n, ∃ c : Fin k,
    g = expandedGoodCode n k T d
      (Sum.inl (Sum.inl (h, c)))) ∧
  expandedSquareValueExplicit (d := d) u i g = 0 ∧
  0 < priceAfterCutoff p ρ g

/-- Total mass deleted on original-good columns after the cutoff. -/
noncomputable def expandedForbiddenMass {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ) : ℝ := by
  classical
  exact ∑ i : Fin (expandedAgentCount n k T),
    ∑ g : Fin (expandedAgentCount n k T),
      if IsExpandedForbiddenAssignment (d := d) u p ρ i g then x i g else 0

/-- The total mass of deleted original-good assignments is at most
the dual slack divided by the cutoff, expressed without division. -/
theorem expandedForbiddenMass_le_totalSlack {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hx : IsMatchingFractional x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (hξ : ∀ i, 0 ≤ ξ i) :
    ρ * expandedForbiddenMass (d := d) u x p ρ ≤
      ∑ i : Fin (expandedAgentCount n k T), s i := by
  classical
  unfold expandedForbiddenMass
  apply thresholdForbiddenMass_le_totalSlack
    (expandedSquareValueExplicit (d := d) u) x α ξ p s
    (IsExpandedForbiddenAssignment (d := d) u p ρ) ρ hx hsupport hξ
  intro i g hforbidden
  rcases hforbidden with ⟨_, hzero, hpositive⟩
  exact ⟨hzero, le_of_lt
    ((priceAfterCutoff_pos_iff p ρ hρ g).mp hpositive)⟩

end FairDivision.FE.Hardness
