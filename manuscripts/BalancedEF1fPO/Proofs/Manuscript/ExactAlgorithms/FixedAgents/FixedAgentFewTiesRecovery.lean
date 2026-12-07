import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentUniformRecovery
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.NearbyFewTies

/-!
# Few-ties perturbation with an exact fair and fPO witness

This combines the mathematical Section 5 generic-value perturbation with
the uniform KKM and Pareto-gap recovery. It does not assert the runtime of
constructing the perturbed table or enumerating its supporting regions.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Every sufficiently small rational perturbation radius admits a nearby
few-ties table together with an exactly fair and fPO balanced allocation
for the original integer instance. -/
theorem exists_few_ties_exact_fair_fpo_of_small_rational_radius
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (anchor : Fin n)
    (v : Fin n → Fin m → ℤ) (V : ℕ)
    (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (eta : ℚ) (gamma : ℝ)
    (heta : 0 < eta) (hetaOne : (eta : ℝ) ≤ 1)
    (hgamma : 0 < gamma)
    (hfairSmall : gamma + 2 * ((m : ℝ) + 1) * (eta : ℝ) < 1)
    (hparetoSmall : 2 * (m : ℝ) * (eta : ℝ) <
      explicitRho n gamma ((n : ℝ) * (m : ℝ) * ((V : ℝ) + 1)) *
        (((1 / (((n + 1).factorial : ℚ) *
          ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^
            (n + 1))) : ℚ) : ℝ)) :
    ∃ w : Fin n → Fin m → ℚ,
      (∀ i g, |w i g - (v i g : ℚ)| ≤ eta) ∧
      (∃ A : BalancedAllocation n m,
        IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 ∧
        ∀ i j : Fin n,
          fairnessResidual hn hmn
            (fun a g => (v a g : ℝ)) A i j ≤ 0) ∧
      ∀ (α ξ : Fin n → ℝ), (∀ i, 0 < α i) →
        (∑ g : Fin m, ((realMaximizingAgents w α ξ g).card - 1)) ≤
          2 * n - 2 ∧
        (supportedAssignments (realMaximizingAgents w α ξ)).card ≤
          2 ^ (2 * n - 2) := by
  obtain ⟨w, hnear, htie⟩ :=
    exists_nearby_rational_few_ties anchor
      (fun i g => (v i g : ℚ)) eta heta
  have hetaR : (0 : ℝ) ≤ eta := by exact_mod_cast (le_of_lt heta)
  have hcloseR (i : Fin n) (g : Fin m) :
      |(w i g : ℝ) - (v i g : ℝ)| ≤ (eta : ℝ) := by
    exact_mod_cast hnear i g
  obtain ⟨A, hfpo, hres⟩ :=
    exists_exact_fair_fpo_uniformly_from_perturbation
      hn hmn v V hv (fun i g => (w i g : ℝ))
      (eta : ℝ) gamma hetaR hetaOne hgamma hcloseR
      hfairSmall hparetoSmall
  exact ⟨w, hnear, ⟨A, hfpo, hres⟩, htie⟩

end FairDivision.FE
