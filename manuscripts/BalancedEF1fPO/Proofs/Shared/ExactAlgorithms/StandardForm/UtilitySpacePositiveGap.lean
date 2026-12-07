import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceKernel
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormUniformGramGap

/-!
# A positive feasible utility-space LP has a uniform positive gain

Combining the mixed-sign nullspace property, support reduction, and the
integer Gram gap removes the need to assume rational optimum attainment.
The still-open front end is the conversion of a genuine fractional Pareto
improvement into a positive rational utility-space LP point.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Any positive rational feasible point of the utility-space improvement
LP yields a basic feasible point with at least the uniform denominator gain. -/
theorem positive_utilitySpace_feasible_gain_ge {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (U : ℕ)
    (hu : ∀ j i, |u j i| ≤ (U : ℤ))
    (hbase : ∀ i, |base i| ≤ (U : ℤ))
    (y : Fin (c + n) → ℚ)
    (hy : StandardFeasible
      ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceRhs i : ℚ)) y)
    (hypos : 0 < standardObjective utilitySpaceCost y) :
    ∃ x : Fin (c + n) → ℚ,
      StandardFeasible
        ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
        (fun i => (utilitySpaceRhs i : ℚ)) x ∧
      IsBasicStandardSolution
        ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)) x ∧
      1 / (((n + 1).factorial : ℚ) *
        ((n + 1) * (2 * U + 1) ^ 2 + 1 : ℕ) ^ (n + 1)) ≤
        standardObjective utilitySpaceCost x := by
  let A := utilitySpaceMatrix u base
  let b := utilitySpaceRhs (n := n)
  obtain ⟨x, hx, hbasic, hge⟩ :=
    exists_basic_standard_solution_objective_ge
      (A.map (Int.castRingHom ℚ)) (fun i => (b i : ℚ))
      utilitySpaceCost y hy
      (utilitySpace_kernel_mixed u base)
  have hxpos : 0 < standardObjective utilitySpaceCost x :=
    lt_of_lt_of_le hypos hge
  have hterm (j : Fin (c + n)) :
      0 ≤ utilitySpaceCost j * x j := by
    rcases utilitySpaceCost_zero_or_one j with hzero | hone
    · simp [hzero]
    · simpa [hone] using hx.1 j
  have hpos : ∃ j : Fin (c + n),
      0 < utilitySpaceCost j * x j := by
    by_contra hnone
    push Not at hnone
    have hsumle : standardObjective utilitySpaceCost x ≤ 0 := by
      unfold standardObjective
      exact Finset.sum_nonpos (fun j _ => hnone j)
    exact (not_le_of_gt hxpos) hsumle
  obtain ⟨j, hjpos⟩ := hpos
  have hjcost : utilitySpaceCost j = 1 := by
    rcases utilitySpaceCost_zero_or_one j with hzero | hone
    · simp [hzero] at hjpos
    · exact hone
  have hjx : 0 < x j := by simpa [hjcost] using hjpos
  have hcoord := positive_basic_integer_standard_coordinate_ge_uniform
    A b x j (2 * U + 1)
    (utilitySpaceMatrix_entry_abs_le u base U hu hbase)
    hx hbasic hjx
  have hsingle : x j ≤ standardObjective utilitySpaceCost x := by
    have h := Finset.single_le_sum
      (fun l (_ : l ∈ (Finset.univ : Finset (Fin (c + n)))) => hterm l)
      (Finset.mem_univ j)
    simpa [standardObjective, hjcost] using h
  refine ⟨x, hx, hbasic, ?_⟩
  exact hcoord.trans hsingle

end FairDivision.FE
