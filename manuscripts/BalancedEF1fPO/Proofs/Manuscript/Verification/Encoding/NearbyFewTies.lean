import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.RealArgmaxFewTies
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonRankPattern

/-!
# Mathematical perturbation theorem with few ties

This assembles the rational grid's generic minor pattern with the real
rank obstruction. It proves the mathematical content of the FE manuscript's
few-ties lemma, including the supported-assignment count. The stated
bit-operation bound still needs a separate executable cost proof.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every rational table has an arbitrarily close rational perturbation for
which all positive real supporting weights have few itemwise ties. -/
theorem exists_nearby_rational_few_ties
    {n m : ℕ} (anchor : Fin n) (v : Fin n → Fin m → ℚ)
    (η : ℚ) (hη : 0 < η) :
    ∃ w : Fin n → Fin m → ℚ,
      (∀ i g, |w i g - v i g| ≤ η) ∧
      ∀ (α ξ : Fin n → ℝ), (∀ i, 0 < α i) →
        (∑ g : Fin m, ((realMaximizingAgents w α ξ g).card - 1)) ≤
          2 * n - 2 ∧
        (supportedAssignments (realMaximizingAgents w α ξ)).card ≤
          2 ^ (2 * n - 2) := by
  obtain ⟨w, hnear, hpattern⟩ :=
    exists_nearby_rational_generic_comparison_rank_pattern anchor v η hη
  refine ⟨w, hnear, ?_⟩
  intro α ξ hα
  exact ⟨real_argmax_extra_choices_le anchor w hpattern α ξ hα,
    real_argmax_supported_assignments_card_le anchor w hpattern α ξ hα⟩

end FairDivision.FE
