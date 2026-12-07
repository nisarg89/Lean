import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.UniformParetoImprovement
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PerturbationEfficiency

/-!
# Exact fPO from a sufficiently accurate perturbed welfare maximum

This combines the arithmetic Pareto-gap half and the analytic perturbation
half of the manuscript's computational Pareto-gap lemma for integer values.
The Gram denominator is larger than the manuscript's determinant bound but
has polynomial bit length.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A balanced integral allocation maximizing perturbed weighted welfare is
fPO for the original integer values when the perturbation is smaller than
the explicit uniform Pareto gap. -/
theorem fpo_of_perturbed_integer_welfare_max {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℤ) (V : ℕ)
    (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (v' : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (A : Allocation n m) (hA : IsBalanced A)
    (ρ η : ℝ) (hη : 0 ≤ η) (hρ : 0 < ρ)
    (hvalues : ∀ i g,
      |v' i g - (v i g : ℝ)| ≤ η)
    (hα : ∀ i, ρ ≤ α i) (hαsum : ∑ i : Fin n, α i = 1)
    (hsmall : 2 * (m : ℝ) * η <
      ρ * (((1 / (((n + 1).factorial : ℚ) *
        ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^
          (n + 1))) : ℚ) : ℝ))
    (hmax : ∀ x : Fin n → Fin m → ℝ, IsBalancedFractional x →
      weightedWelfare v' α x ≤
        weightedWelfare v' α (integralFractional A)) :
    IsConstrainedFPO (fun i g => (v i g : ℝ)) A := by
  let gap : ℝ :=
    (((1 / (((n + 1).factorial : ℚ) *
      ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^
        (n + 1))) : ℚ) : ℝ)
  apply fpo_of_perturbed_welfare_max_of_gap
    (fun i g => (v i g : ℝ)) v' α A ρ gap η
    hη hρ hvalues hα hαsum hsmall ?_ hmax
  intro hnot
  classical
  unfold IsConstrainedFPO at hnot
  push_neg at hnot
  obtain ⟨x, hx, hdom, hstrict⟩ := hnot
  have hbetter (i : Fin n) :
      (integerUtility v A i : ℝ) ≤
        fractionalValue (fun a g => (v a g : ℝ)) x i := by
    rw [integerUtility_cast_real]
    exact hdom i
  obtain ⟨i, hi⟩ := hstrict
  have hstrict' : ∃ i : Fin n,
      (integerUtility v A i : ℝ) <
        fractionalValue (fun a g => (v a g : ℝ)) x i := by
    refine ⟨i, ?_⟩
    rw [integerUtility_cast_real]
    exact hi
  obtain ⟨z, hz, hdomz, hgainz⟩ :=
    exists_uniform_balanced_pareto_improvement
      hn v V hv A hA x hx hbetter hstrict'
  refine ⟨z, hz, ?_, ?_⟩
  · intro j
    rw [← integerUtility_cast_real]
    exact hdomz j
  · simpa only [integerUtility_cast_real] using hgainz

end FairDivision.FE
