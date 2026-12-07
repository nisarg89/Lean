import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceParetoWitness
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceRealGap
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilityVectorBounds

/-!
# Uniform gain against a fractional Pareto improvement

Rectangular Birkhoff gives a finite convex decomposition of every balanced
fractional allocation. Positive-weight projected permutations are balanced;
zero-weight terms are replaced by the baseline balanced allocation. The
finite utility-space LP therefore uses only balanced integral columns.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- If a balanced fractional allocation weakly improves every agent over a
balanced integral allocation and strictly improves one, a finite family of
balanced integral utility vectors has a basic rational LP point with the
explicit positive gain. -/
theorem fractional_pareto_improvement_has_uniform_gap {n m : ℕ}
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
    ∃ (c : ℕ)
      (family : Fin c → {B : Allocation n m // IsBalanced B})
      (y : Fin (c + n) → ℚ),
      StandardFeasible
        ((utilitySpaceMatrix
          (fun j i => integerUtility v (family j).1 i)
          (integerUtility v A)).map (Int.castRingHom ℚ))
        (fun i => (utilitySpaceRhs i : ℚ)) y ∧
      IsBasicStandardSolution
        ((utilitySpaceMatrix
          (fun j i => integerUtility v (family j).1 i)
          (integerUtility v A)).map (Int.castRingHom ℚ)) y ∧
      1 / (((n + 1).factorial : ℚ) *
        ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^ (n + 1)) ≤
        standardObjective utilitySpaceCost y := by
  obtain ⟨c,family,t,htnonneg,htsum,hgain,hstrictgain⟩ :=
    fractional_pareto_improvement_has_finite_utility_witness hn v A hA x hx hbetter hstrict
  obtain ⟨y,hy,hbasic,hgap⟩ := finite_utility_improvement_gain_ge
    (fun j i => integerUtility v (family j).1 i) (integerUtility v A) (m*V)
    (fun j i => integerUtility_abs_le v V hv (family j).1 i)
    (fun i => integerUtility_abs_le v V hv A i)
    t htnonneg htsum hgain hstrictgain
  exact ⟨c,family,y,hy,hbasic,hgap⟩

end FairDivision.FE
