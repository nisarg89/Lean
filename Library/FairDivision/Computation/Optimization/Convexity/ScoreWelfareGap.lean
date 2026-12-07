import FairDivision.Computation.Optimization.Convexity.ScoreMax
import FairDivision.Computation.Optimization.Flow.IntegralOptimum

/-!
# Welfare loss under the price-prefix perturbation

A maximizer of weighted welfare plus `eps` times the nonnegative bounded
prefix potential loses at most `eps` times the uniform prefix bound in its
unperturbed weighted welfare.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A perturbed-score maximizer is uniformly close to an exact integral
weighted-welfare optimum. -/
theorem scoreMax_welfare_gap {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (p : Fin m → ℝ) (eps M : ℝ)
    (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M)
    (A : Allocation n m) (hA : IsScoreMax v α p eps A) :
    ∃ Aopt : Allocation n m, IsBalanced Aopt ∧
      (∀ x : Fin n → Fin m → ℝ, IsBalancedFractional x →
        weightedWelfare v α x ≤
          weightedWelfare v α (integralFractional Aopt)) ∧
      0 ≤ weightedWelfare v α (integralFractional Aopt) -
        weightedWelfare v α (integralFractional A) ∧
      weightedWelfare v α (integralFractional Aopt) -
        weightedWelfare v α (integralFractional A) ≤
          eps * pricePrefixBound n m M := by
  obtain ⟨Aopt, hAopt, hmax⟩ :=
    exists_weighted_integral_max hn v α
  have hAwelfare := hmax (integralFractional A)
    (balanced_integral_fractional A hA.1)
  have hscore := hA.2 Aopt hAopt
  have hφnon := pricePrefixPotential_nonneg p Aopt
  have hφle := pricePrefixPotential_le_bound p A M hM hp
  have hmulnon := mul_nonneg heps hφnon
  have hmulle := mul_le_mul_of_nonneg_left hφle heps
  unfold balancedScore at hscore
  refine ⟨Aopt, hAopt, hmax, sub_nonneg.mpr hAwelfare, ?_⟩
  linarith

end FairDivision.Optimization
