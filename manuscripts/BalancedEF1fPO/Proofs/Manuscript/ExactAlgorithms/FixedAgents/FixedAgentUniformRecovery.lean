import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentParameterBounds
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentPerturbationRecovery

/-!
# Fixed-agent correctness with a preselected weight floor

The floor below depends only on the original integer table's dimensions,
entry bound, and fairness tolerance. It is therefore fixed before the
nearby generic rational values are constructed.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The Section 5 witness, exact fairness, and fPO transfer with parameters
chosen uniformly for every sufficiently close perturbed table. -/
theorem exists_exact_fair_fpo_uniformly_from_perturbation {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℤ) (V : ℕ)
    (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (w : Fin n → Fin m → ℝ)
    (η gamma : ℝ)
    (hη : 0 ≤ η) (hηOne : η ≤ 1) (hgamma : 0 < gamma)
    (hclose : ∀ i g, |w i g - (v i g : ℝ)| ≤ η)
    (hfairSmall : gamma + 2 * ((m : ℝ) + 1) * η < 1)
    (hparetoSmall : 2 * (m : ℝ) * η <
      explicitRho n gamma ((n : ℝ) * (m : ℝ) * ((V : ℝ) + 1)) *
        (((1 / (((n + 1).factorial : ℚ) *
          ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^
            (n + 1))) : ℚ) : ℝ)) :
    ∃ A : BalancedAllocation n m,
      IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 ∧
      ∀ i j : Fin n,
        fairnessResidual hn hmn
          (fun a g => (v a g : ℝ)) A i j ≤ 0 := by
  let M : ℝ := (n : ℝ) * (m : ℝ) * ((V : ℝ) + 1)
  let rho : ℝ := explicitRho n gamma M
  have hMnonneg : 0 ≤ M := by dsimp [M]; positivity
  have hbound : valueL1Bound w ≤ M := by
    exact valueL1Bound_perturbed_integer_le v V hv w η hηOne hclose
  obtain ⟨hrho, hrhoUpper, hbase⟩ :=
    explicitRho_margin_of_valueL1Bound_le hn w gamma M
      hgamma hMnonneg hbound
  exact exists_exact_fair_fpo_of_small_perturbation
    hn hmn v V hv w η rho gamma hη hrho hgamma hclose
    hrhoUpper hbase hfairSmall hparetoSmall

end FairDivision.FE
