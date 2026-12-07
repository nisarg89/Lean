import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpacePaperPositiveGap

/-!
Finite utility families with the manuscript's uncentered equality matrix.
The finite utility-family arithmetic backend for the manuscript Pareto gap.
Arbitrary allocation-polytope recovery is supplied separately.
-/

set_option autoImplicit false

namespace FairDivision.FE

def utilitySpaceUncenteredRhs {n : ℕ} (base : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.addCases base (fun _ : Fin 1 => 1)

theorem utilitySpace_uncentered_feasible_iff {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ)
    (x : Fin (c + n) → ℚ) :
    StandardFeasible
      ((utilitySpaceMatrix u (fun _ => 0)).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceUncenteredRhs base i : ℚ)) x ↔
    StandardFeasible ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceRhs i : ℚ)) x := by
  have hLast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
    apply Fin.ext
    rfl
  have hDifference (i : Fin n) :
      (∑ j : Fin c, ((u j i - base i : ℤ) : ℚ) * x (Fin.castAdd n j)) =
        (∑ j : Fin c, ((u j i : ℤ) : ℚ) * x (Fin.castAdd n j)) -
          (base i : ℚ) * ∑ j : Fin c, x (Fin.castAdd n j) := by
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  constructor
  · intro hx
    have hNorm := congrFun hx.2 (Fin.last n)
    rw [utilitySpaceMatrix_normalization_row] at hNorm
    have hSum : (∑ j : Fin c, x (Fin.castAdd n j)) = 1 := by
      simpa only [hLast, utilitySpaceUncenteredRhs, Fin.addCases_right,
        Int.cast_one] using hNorm
    refine ⟨hx.1, ?_⟩
    funext row
    induction row using Fin.addCases with
    | left i =>
      have hRow := congrFun hx.2 (Fin.castAdd 1 i)
      rw [utilitySpaceMatrix_gain_row] at hRow ⊢
      simp only [utilitySpaceUncenteredRhs, Fin.addCases_left,
        sub_zero] at hRow
      simp only [utilitySpaceRhs, Fin.addCases_left, Int.cast_zero]
      rw [hDifference, hSum, mul_one]
      linarith
    | right last =>
      have hZero : last = (0 : Fin 1) := Subsingleton.elim _ _
      subst last
      rw [← hLast, utilitySpaceMatrix_normalization_row]
      simpa only [hLast, utilitySpaceRhs, Fin.addCases_right, Int.cast_one]
        using hSum
  · intro hx
    have hNorm := congrFun hx.2 (Fin.last n)
    rw [utilitySpaceMatrix_normalization_row] at hNorm
    have hSum : (∑ j : Fin c, x (Fin.castAdd n j)) = 1 := by
      simpa only [hLast, utilitySpaceRhs, Fin.addCases_right, Int.cast_one]
        using hNorm
    refine ⟨hx.1, ?_⟩
    funext row
    induction row using Fin.addCases with
    | left i =>
      have hRow := congrFun hx.2 (Fin.castAdd 1 i)
      rw [utilitySpaceMatrix_gain_row] at hRow ⊢
      simp only [utilitySpaceRhs, Fin.addCases_left, Int.cast_zero] at hRow
      rw [hDifference, hSum, mul_one] at hRow
      simp only [utilitySpaceUncenteredRhs, Fin.addCases_left, sub_zero]
      linarith
    | right last =>
      have hZero : last = (0 : Fin 1) := Subsingleton.elim _ _
      subst last
      rw [← hLast, utilitySpaceMatrix_normalization_row]
      simpa only [hLast, utilitySpaceUncenteredRhs, Fin.addCases_right,
        Int.cast_one] using hSum

theorem utilitySpace_uncentered_entry_abs_le {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (U : ℕ)
    (hu : ∀ j i, |u j i| ≤ (U : ℤ))
    (row : Fin (n + 1)) (col : Fin (c + n)) :
    |utilitySpaceMatrix u (fun _ => 0) row col| ≤ ((U + 1 : ℕ) : ℤ) := by
  induction row using Fin.addCases with
  | left i =>
    induction col using Fin.addCases with
    | left j =>
      simp only [utilitySpaceMatrix, Fin.addCases_left, sub_zero]
      have h := hu j i
      exact h.trans (by push_cast; omega)
    | right j =>
      by_cases hij : i = j <;> simp [utilitySpaceMatrix, hij] <;> omega
  | right last =>
    induction col using Fin.addCases with
    | left j => simp [utilitySpaceMatrix] <;> omega
    | right j => simp [utilitySpaceMatrix] <;> omega

/-- The existing utility LP's positive optimum, with the exact original
matrix coefficient bound U+1 and n+1 equality rows. -/
theorem positive_utilitySpace_real_gain_ge_manuscript {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (U : ℕ)
    (hu : ∀ j i, |u j i| ≤ (U : ℤ))
    (hbase : ∀ i, |base i| ≤ (U : ℤ))
    (x : Fin (c + n) → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hEq : (((utilitySpaceMatrix u (fun _ => 0)).map (Int.castRingHom ℚ)).map
      (Rat.castHom ℝ)).mulVec x =
        fun i => ((utilitySpaceUncenteredRhs base i : ℚ) : ℝ))
    (hPos : 0 < ∑ j : Fin (c + n), (utilitySpaceCost j : ℝ) * x j) :
    ∃ y, IsOptimalStandardSolution
      ((utilitySpaceMatrix u (fun _ => 0)).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceUncenteredRhs base i : ℚ)) utilitySpaceCost y ∧
      IsBasicStandardSolution
        ((utilitySpaceMatrix u (fun _ => 0)).map (Int.castRingHom ℚ)) y ∧
      1 / (((n + 1).factorial : ℚ) * (U + 1 : ℚ) ^ (n + 1)) ≤
        standardObjective utilitySpaceCost y := by
  obtain ⟨y, hy, hyPos⟩ := rational_positive_standard_of_real
    ((utilitySpaceMatrix u (fun _ => 0)).map (Int.castRingHom ℚ))
    (fun i => (utilitySpaceUncenteredRhs base i : ℚ)) utilitySpaceCost x hx hEq hPos
  have hyCentered := (utilitySpace_uncentered_feasible_iff u base y).mp hy
  obtain ⟨z, hz, hzPos⟩ :=
    utilitySpace_has_positive_optimum u base U hu hbase y hyCentered hyPos
  have hzUncentered : IsOptimalStandardSolution
      ((utilitySpaceMatrix u (fun _ => 0)).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceUncenteredRhs base i : ℚ)) utilitySpaceCost z := by
    refine ⟨(utilitySpace_uncentered_feasible_iff u base z).mpr hz.1, ?_⟩
    intro q hq
    exact hz.2 q ((utilitySpace_uncentered_feasible_iff u base q).mp hq)
  have hc := utilitySpace_columns_pos_of_feasible u base y hyCentered
  have hSpan := utilitySpaceMatrix_span_eq_top u (fun _ => 0) ⟨0, hc⟩
  obtain ⟨q, hq, hBasic, hGap⟩ := positive_optimal_standard_gain_ge_basis
    (utilitySpaceMatrix u (fun _ => 0)) (utilitySpaceUncenteredRhs base)
    utilitySpaceCost (U + 1) (by omega)
    (utilitySpace_uncentered_entry_abs_le u U hu) hSpan
    utilitySpaceCost_zero_or_one ⟨z, hzUncentered, hzPos⟩
  refine ⟨q, hq, hBasic, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hGap

/-- Specialization to the manuscript's allocation-utility bound mV. -/
theorem positive_utilitySpace_real_gain_ge_exact_paper {n m c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (V : ℕ)
    (hu : ∀ j i, |u j i| ≤ ((m * V : ℕ) : ℤ))
    (hbase : ∀ i, |base i| ≤ ((m * V : ℕ) : ℤ))
    (x : Fin (c + n) → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hEq : (((utilitySpaceMatrix u (fun _ => 0)).map (Int.castRingHom ℚ)).map
      (Rat.castHom ℝ)).mulVec x =
        fun i => ((utilitySpaceUncenteredRhs base i : ℚ) : ℝ))
    (hPos : 0 < ∑ j : Fin (c + n), (utilitySpaceCost j : ℝ) * x j) :
    ∃ y, IsOptimalStandardSolution
      ((utilitySpaceMatrix u (fun _ => 0)).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceUncenteredRhs base i : ℚ)) utilitySpaceCost y ∧
      IsBasicStandardSolution
        ((utilitySpaceMatrix u (fun _ => 0)).map (Int.castRingHom ℚ)) y ∧
      1 / (((n + 1).factorial : ℚ) * ((m : ℚ) * V + 1) ^ (n + 1)) ≤
        standardObjective utilitySpaceCost y := by
  simpa only [Nat.cast_mul] using
    positive_utilitySpace_real_gain_ge_manuscript u base (m * V)
      hu hbase x hx hEq hPos

end FairDivision.FE

#print axioms FairDivision.FE.positive_utilitySpace_real_gain_ge_exact_paper
