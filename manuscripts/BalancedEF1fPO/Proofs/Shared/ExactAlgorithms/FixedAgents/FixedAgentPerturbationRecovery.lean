import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.QuantitativeWitness
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ResidualPerturbation
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.IntegerResidual
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PerturbedIntegerEfficiency

/-!
# Recovering exact integer fairness and fPO from the perturbed witness

This assembles the mathematical correctness part of the fixed-agent search.
A sufficiently small rational perturbation has a nearly fair positive-weight
welfare maximizer by the quantitative KKM certificate. Integrality rounds
its original-value residuals to zero, and the utility-space Pareto gap
transfers fPO back to the original values. The implementation and bit-cost
of finding the perturbation and the maximizing allocation are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Under the manuscript's strict parameter inequalities, the perturbed
quantitative witness is exactly fair and fPO for the original integers. -/
theorem exists_exact_fair_fpo_of_small_perturbation {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℤ) (V : ℕ)
    (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (w : Fin n → Fin m → ℝ)
    (η rho gamma : ℝ)
    (hη : 0 ≤ η) (hrho : 0 < rho) (hgamma : 0 < gamma)
    (hclose : ∀ i g, |w i g - (v i g : ℝ)| ≤ η)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (hbase :
      (n : ℝ) * (2 * rho * valueL1Bound w) <
        gamma * (1 / (n : ℝ) - rho) -
          4 * rho * valueL1Bound w)
    (hfairSmall : gamma + 2 * ((m : ℝ) + 1) * η < 1)
    (hparetoSmall : 2 * (m : ℝ) * η <
      rho * (((1 / (((n + 1).factorial : ℚ) *
        ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^
          (n + 1))) : ℚ) : ℝ)) :
    ∃ A : BalancedAllocation n m,
      IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 ∧
      ∀ i j : Fin n,
        fairnessResidual hn hmn
          (fun a g => (v a g : ℝ)) A i j ≤ 0 := by
  obtain ⟨A, α, hα, hαsum, hmax, hfair⟩ :=
    exists_approx_fair_weighted_at_rho hn hmn w rho gamma
      hrho hgamma hrhoUpper hbase
  have hfpo : IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 :=
    fpo_of_perturbed_integer_welfare_max hn v V hv w α A.1 A.2
      rho η hη hrho hclose hα hαsum hparetoSmall hmax
  refine ⟨A, hfpo, ?_⟩
  intro i j
  have hclose' : ∀ a g, |(v a g : ℝ) - w a g| ≤ η := by
    intro a g
    simpa only [abs_sub_comm] using hclose a g
  have hbound := fairnessResidual_le_perturbed hn hmn
    (fun a g => (v a g : ℝ)) w η hη hclose' A i j
  have hlt : fairnessResidual hn hmn
      (fun a g => (v a g : ℝ)) A i j < 1 := by
    linarith [hfair i j]
  exact integer_fairnessResidual_nonpos_of_lt_one hn hmn v A i j hlt

end FairDivision.FE
