import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormPositiveBasis

/-!
# Basic solutions of bounded rational standard-form programs

A bounded nonempty feasible set has no nonzero coordinatewise nonnegative
nullspace direction. Consequently every nonzero nullspace direction has both
signs, and the existing support-reduction theorem can preserve any objective
threshold while moving to a basic feasible point.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Uniform coordinate boundedness rules out nonnegative null directions
at a nonempty standard-form feasible set. -/
theorem standardForm_no_nonnegative_null_of_bounded {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y)
    (B : ℚ)
    (hbounded : ∀ z : Fin c → ℚ,
      StandardFeasible A b z → ∀ j, z j ≤ B)
    (d : Fin c → ℚ) (hd : A.mulVec d = 0)
    (hdnonneg : ∀ j, 0 ≤ d j) : d = 0 := by
  by_contra hne
  have hpos : ∃ j, 0 < d j := by
    by_contra hnot
    push_neg at hnot
    apply hne
    funext j
    exact le_antisymm (hnot j) (hdnonneg j)
  obtain ⟨j, hj⟩ := hpos
  let t : ℚ := (B - y j + 1) / d j
  have hnum : 0 < B - y j + 1 := by
    have := hbounded y hy j
    linarith
  have ht : 0 < t := div_pos hnum hj
  let z : Fin c → ℚ := y + t • d
  have hznonneg : ∀ k, 0 ≤ z k := by
    intro k
    change 0 ≤ y k + t * d k
    have hprod : 0 ≤ t * d k := mul_nonneg ht.le (hdnonneg k)
    exact add_nonneg (hy.1 k) hprod
  have hz : StandardFeasible A b z :=
    standardFeasible_add_null A b y d t hy hd hznonneg
  have hB := hbounded z hz j
  have hval : z j = B + 1 := by
    dsimp [z, t]
    field_simp [ne_of_gt hj]
    ring
  rw [hval] at hB
  linarith

/-- Every nonzero nullspace direction of a nonempty bounded standard-form
program has both a positive and a negative coordinate. -/
theorem standardForm_mixed_null_of_bounded {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y)
    (B : ℚ)
    (hbounded : ∀ z : Fin c → ℚ,
      StandardFeasible A b z → ∀ j, z j ≤ B) :
    ∀ d : Fin c → ℚ, A.mulVec d = 0 → d ≠ 0 →
      (∃ j, 0 < d j) ∧ (∃ j, d j < 0) := by
  intro d hd hne
  have hminus : ∃ j, d j < 0 := by
    by_contra hnot
    push_neg at hnot
    have hzero := standardForm_no_nonnegative_null_of_bounded
      A b y hy B hbounded d hd hnot
    exact hne hzero
  have hdneg : A.mulVec (-d) = 0 := by
    calc
      A.mulVec (-d) = A.mulVec ((-1 : ℚ) • d) := by simp
      _ = (-1 : ℚ) • A.mulVec d := by rw [Matrix.mulVec_smul]
      _ = 0 := by rw [hd]; simp
  have hplus : ∃ j, 0 < d j := by
    have hne_neg : -d ≠ 0 := by
      intro h
      apply hne
      simpa using congrArg Neg.neg h
    have hnegneg : ∃ j, (-d) j < 0 := by
      by_contra hnot
      push_neg at hnot
      have hzero := standardForm_no_nonnegative_null_of_bounded
        A b y hy B hbounded (-d) hdneg hnot
      exact hne_neg hzero
    obtain ⟨j, hj⟩ := hnegneg
    exact ⟨j, by simpa using hj⟩
  exact ⟨hplus, hminus⟩

/-- A bounded rational standard-form system has a basic feasible point
whose objective is at least that of any supplied feasible point. -/
theorem exists_basic_standard_solution_objective_ge_of_bounded {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ) (y : Fin c → ℚ)
    (hy : StandardFeasible A b y)
    (B : ℚ)
    (hbounded : ∀ z : Fin c → ℚ,
      StandardFeasible A b z → ∀ j, z j ≤ B) :
    ∃ x : Fin c → ℚ,
      StandardFeasible A b x ∧
      IsBasicStandardSolution A x ∧
      standardObjective cost y ≤ standardObjective cost x := by
  exact exists_basic_standard_solution_objective_ge A b cost y hy
    (standardForm_mixed_null_of_bounded A b y hy B hbounded)

end FairDivision.FE
