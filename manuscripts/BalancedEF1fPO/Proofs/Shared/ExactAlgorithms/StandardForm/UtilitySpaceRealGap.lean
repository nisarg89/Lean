import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpacePositiveGap
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalStandardFormTransfer
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceRealPoint

/-!
# Uniform utility-space gain from a real Pareto-improvement LP point

The manuscript's finite utility-space LP begins with real convex
combinations of integral allocation vectors. The rational Farkas transfer
and objective-preserving basic support reduction give a uniform positive
gain without assuming a rational optimizer has already been chosen.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A real positive feasible point in the integer utility-space LP forces
a basic rational feasible point with the explicit uniform Gram gain. -/
theorem positive_utilitySpace_real_gain_ge {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (U : ℕ)
    (hu : ∀ j i, |u j i| ≤ (U : ℤ))
    (hbase : ∀ i, |base i| ≤ (U : ℤ))
    (x : Fin (c + n) → ℝ)
    (hxnonneg : ∀ j, 0 ≤ x j)
    (hxeq : (((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)).map
        (Rat.castHom ℝ)).mulVec x =
      fun i => ((utilitySpaceRhs i : ℚ) : ℝ))
    (hxpos : 0 < ∑ j : Fin (c + n),
      (utilitySpaceCost j : ℝ) * x j) :
    ∃ y : Fin (c + n) → ℚ,
      StandardFeasible
        ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
        (fun i => (utilitySpaceRhs i : ℚ)) y ∧
      IsBasicStandardSolution
        ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)) y ∧
      1 / (((n + 1).factorial : ℚ) *
        ((n + 1) * (2 * U + 1) ^ 2 + 1 : ℕ) ^ (n + 1)) ≤
        standardObjective utilitySpaceCost y := by
  obtain ⟨y, hy, hypos⟩ := rational_positive_standard_of_real
    ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
    (fun i => (utilitySpaceRhs i : ℚ)) utilitySpaceCost
    x hxnonneg hxeq hxpos
  exact positive_utilitySpace_feasible_gain_ge
    u base U hu hbase y hy hypos

/-- The manuscript's finite utility-vector inequality implies an explicit
positive gain at a basic rational point, even when the original convex
combination has real coefficients. -/
theorem finite_utility_improvement_gain_ge {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (U : ℕ)
    (hu : ∀ j i, |u j i| ≤ (U : ℤ))
    (hbase : ∀ i, |base i| ≤ (U : ℤ))
    (t : Fin c → ℝ)
    (htnonneg : ∀ j, 0 ≤ t j)
    (htsum : ∑ j : Fin c, t j = 1)
    (hgain : ∀ i : Fin n,
      0 ≤ ∑ j : Fin c, t j * ((u j i - base i : ℤ) : ℝ))
    (hstrict : ∃ i : Fin n,
      0 < ∑ j : Fin c, t j * ((u j i - base i : ℤ) : ℝ)) :
    ∃ y : Fin (c + n) → ℚ,
      StandardFeasible
        ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
        (fun i => (utilitySpaceRhs i : ℚ)) y ∧
      IsBasicStandardSolution
        ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)) y ∧
      1 / (((n + 1).factorial : ℚ) *
        ((n + 1) * (2 * U + 1) ^ 2 + 1 : ℕ) ^ (n + 1)) ≤
        standardObjective utilitySpaceCost y := by
  let x := utilitySpaceRealPoint u base t
  obtain ⟨hxnonneg, hxeq, hxpos⟩ :=
    utilitySpaceRealPoint_feasible_positive u base t
      htnonneg htsum hgain hstrict
  exact positive_utilitySpace_real_gain_ge
    u base U hu hbase x hxnonneg hxeq hxpos

end FairDivision.FE
