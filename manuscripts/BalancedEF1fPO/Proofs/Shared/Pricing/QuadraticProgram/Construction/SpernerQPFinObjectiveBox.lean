import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPInputBox
import ArithmeticPrograms.QuadraticProgramming.DiagonalQPObjectiveBoxBound

/-!
# A numerical objective envelope for the FE selected-price QP

The Fin-indexed QP has quadratic coefficients of magnitude at most the
regularization parameter, linear coefficients of magnitude at most the bundle
quota or one, and all feasible coordinates in the manuscript's box. Thus one
polynomial-size expression bounds the objective at every feasible point.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace FairDivision.FE

/-- The exact selected-price quadratic coefficient is zero or lambda. -/
theorem spernerQPFinQuadratic_abs_le {n m : ℕ}
    (lam : ℚ) (j : Fin (spernerQPVarCount n m)) :
    |(spernerQPFinQuadratic lam j : ℝ)| ≤ |(lam : ℝ)| := by
  cases hcol : (spernerQPVarFinEquiv n m).symm j with
  | xi i =>
      simp [spernerQPFinQuadratic, spernerQPQuadratic, hcol]
  | price g =>
      simp [spernerQPFinQuadratic, spernerQPQuadratic, hcol]
  | positiveXi i =>
      simp [spernerQPFinQuadratic, spernerQPQuadratic, hcol]

/-- The exact selected-price linear coefficient is the bundle quota or one. -/
theorem spernerQPFinLinear_abs_le {n m : ℕ}
    (j : Fin (spernerQPVarCount n m)) :
    |(spernerQPFinLinear j : ℝ)| ≤
      max (((m / n : ℕ) : ℝ)) 1 := by
  have h := spernerQPLinear_abs_le
    ((spernerQPVarFinEquiv n m).symm j)
  exact_mod_cast h

/-- Reindexing the literal box rows bounds every coordinate of a real
Fin-indexed feasible QP vector. -/
theorem spernerQPFinFeasible_abs_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ)
    (x : Fin (spernerQPVarCount n m) → ℝ)
    (hx : ∀ i : Fin (spernerQPRowCount n m),
      (∑ j : Fin (spernerQPVarCount n m),
        (spernerQPFinUpperMatrix i j : ℝ) * x j) ≤
          (spernerQPFinUpperBound v rho M₀ w i : ℝ)) :
    ∀ j, |x j| ≤ (M₀ : ℝ) := by
  let xNamed : SpernerQPVar n m → ℝ :=
    fun col => x ((spernerQPVarFinEquiv n m) col)
  have hback (j : Fin (spernerQPVarCount n m)) :
      xNamed ((spernerQPVarFinEquiv n m).symm j) = x j := by
    dsimp [xNamed]
    exact congrArg x ((spernerQPVarFinEquiv n m).apply_symm_apply j)
  have hnamed : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
        spernerQPRealVectorRowValue row xNamed := by
    apply (spernerQPFinUpperMatrix_real_feasible
      v rho M₀ w xNamed).mp
    intro i
    simpa only [hback] using hx i
  intro j
  have hj := spernerQPRealVector_abs_le_of_rows
    v rho M₀ w xNamed hnamed
    ((spernerQPVarFinEquiv n m).symm j)
  simpa only [hback] using hj

/-- One explicit objective bound covers every feasible point, including
the real optimum and the explicit strictly feasible rational point. -/
theorem spernerQPFinObjective_abs_le_of_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ)
    (hM₀ : 0 ≤ M₀)
    (x : Fin (spernerQPVarCount n m) → ℝ)
    (hx : ∀ i : Fin (spernerQPRowCount n m),
      (∑ j : Fin (spernerQPVarCount n m),
        (spernerQPFinUpperMatrix i j : ℝ) * x j) ≤
          (spernerQPFinUpperBound v rho M₀ w i : ℝ)) :
    |Optimization.diagonalQuadraticRealObjective
        (spernerQPFinQuadratic lam) spernerQPFinLinear x| ≤
      (spernerQPVarCount n m : ℝ) *
        (|(lam : ℝ)| * (M₀ : ℝ)^2 +
          max (((m / n : ℕ) : ℝ)) 1 * (M₀ : ℝ)) := by
  apply Optimization.diagonalQuadraticRealObjective_abs_le_of_box
    (spernerQPFinQuadratic lam) spernerQPFinLinear x
    (M₀ : ℝ) |(lam : ℝ)| (max (((m / n : ℕ) : ℝ)) 1)
  · exact_mod_cast hM₀
  · exact abs_nonneg _
  · exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  · exact spernerQPFinFeasible_abs_le v rho M₀ w x hx
  · exact spernerQPFinQuadratic_abs_le lam
  · exact spernerQPFinLinear_abs_le

end FairDivision.FE
