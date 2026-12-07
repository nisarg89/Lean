import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceParetoGap
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceWitnessRecovery

/-!
# The quantitative Pareto-improvement conclusion

The utility-space basic point is converted back into a balanced fractional
allocation. This proves the first half of the manuscript's computational
Pareto-gap lemma with the explicit Gram-denominator bound stated below.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Any strict balanced fractional Pareto improvement can be replaced by a
balanced fractional Pareto improvement whose total gain has an explicit,
input-size-independent positive lower bound. -/
theorem exists_uniform_balanced_pareto_improvement {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℤ) (V : ℕ)
    (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (A : Allocation n m) (hA : IsBalanced A)
    (x : Fin n → Fin m → ℝ) (hx : IsBalancedFractional x)
    (hbetter : ∀ i : Fin n,
      (integerUtility v A i : ℝ) ≤
        fractionalValue (fun a g => (v a g : ℝ)) x i)
    (hstrict : ∃ i : Fin n,
      (integerUtility v A i : ℝ) <
        fractionalValue (fun a g => (v a g : ℝ)) x i) :
    ∃ z : Fin n → Fin m → ℝ,
      IsBalancedFractional z ∧
      (∀ i : Fin n,
        (integerUtility v A i : ℝ) ≤
          fractionalValue (fun a g => (v a g : ℝ)) z i) ∧
      (((1 / (((n + 1).factorial : ℚ) *
        ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^ (n + 1))) : ℚ) : ℝ) ≤
        (∑ i : Fin n,
          (fractionalValue (fun a g => (v a g : ℝ)) z i -
            (integerUtility v A i : ℝ))) := by
  obtain ⟨c, family, y, hy, _hbasic, hgap⟩ :=
    fractional_pareto_improvement_has_uniform_gap
      hn v V hv A hA x hx hbetter hstrict
  obtain ⟨z, hz, hgain⟩ :=
    utilitySpace_feasible_recovers_fractional v A family y hy
  refine ⟨z, hz, ?_, ?_⟩
  · intro i
    have hnonneg : 0 ≤ (y (Fin.natAdd c i) : ℝ) := by
      exact_mod_cast hy.1 (Fin.natAdd c i)
    linarith [hgain i]
  · have hgapR :
        (((1 / (((n + 1).factorial : ℚ) *
          ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^
            (n + 1))) : ℚ) : ℝ) ≤
          (standardObjective utilitySpaceCost y : ℝ) := by
        exact_mod_cast hgap
    rw [utilitySpaceCost_eq_sum_gains] at hgapR
    have hsum :
        (↑(∑ i : Fin n, y (Fin.natAdd c i)) : ℝ) =
          ∑ i : Fin n,
            (fractionalValue (fun a g => (v a g : ℝ)) z i -
              (integerUtility v A i : ℝ)) := by
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      exact (hgain i).symm
    calc
      _ ≤ (↑(∑ i : Fin n, y (Fin.natAdd c i)) : ℝ) := hgapR
      _ = _ := hsum

end FairDivision.FE
