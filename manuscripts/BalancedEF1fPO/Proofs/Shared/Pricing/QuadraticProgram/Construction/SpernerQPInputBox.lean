import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPFiniteUpperProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPStrictRealRows
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTInputBounds

/-!
# Input-derived geometry for the Fin-indexed selected-price QP

Every integer upper-row coefficient has magnitude at most one, so a uniform
coordinate displacement has row cost at most the variable count. The literal
box rows bound every coordinate of an arbitrary real feasible vector. These
are the FE-specific hypotheses needed by the generic threshold-ball theorem.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace FairDivision.FE

/-- Integer upper-row entries have magnitude at most one after the fixed
Fin reindexing. -/
theorem spernerQPFinUpperMatrix_abs_le_one {n m : ℕ}
    (i : Fin (spernerQPRowCount n m))
    (j : Fin (spernerQPVarCount n m)) :
    |(spernerQPFinUpperMatrix i j : ℝ)| ≤ 1 := by
  let row := (spernerQPRowFinEquiv n m).symm i
  let col := (spernerQPVarFinEquiv n m).symm j
  have hfloor :
      (((spernerQPRowCoefficient row col).floor : ℤ) : ℝ) =
        (spernerQPRowCoefficient row col : ℝ) := by
    exact_mod_cast spernerQPRowCoefficient_floor row col
  have hentry :
      (spernerQPFinUpperMatrix i j : ℝ) =
        -(spernerQPRowCoefficient row col : ℝ) := by
    simp only [spernerQPFinUpperMatrix, spernerQPIntegerUpperMatrix,
      Int.cast_neg]
    exact congrArg Neg.neg hfloor
  rw [hentry, abs_neg]
  exact_mod_cast spernerQPRowCoefficient_abs_le_one row col

/-- The variable count itself bounds the row one-norm of the exact
integer matrix, uniformly over all numerical FE inputs. -/
theorem spernerQPFinUpperMatrix_row_l1 {n m : ℕ}
    (i : Fin (spernerQPRowCount n m)) :
    (∑ j : Fin (spernerQPVarCount n m),
      |(spernerQPFinUpperMatrix i j : ℝ)|) ≤
        (spernerQPVarCount n m : ℝ) := by
  calc
    (∑ j : Fin (spernerQPVarCount n m),
      |(spernerQPFinUpperMatrix i j : ℝ)|) ≤
        ∑ _j : Fin (spernerQPVarCount n m), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          exact spernerQPFinUpperMatrix_abs_le_one i j
    _ = (spernerQPVarCount n m : ℝ) := by simp

/-- The manuscript's strict rational point supplies a real quarter-unit
slack in every Fin-indexed upper inequality. -/
theorem spernerQPFinStrictPoint_slack {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho : ℚ)
    (w : Fin n → ℚ) (V : ℚ) (hV : 0 ≤ V)
    (hweighted : ∀ i g,
      |spernerRationalWeight n rho w i * v i g| ≤ V)
    (i : Fin (spernerQPRowCount n m)) :
    (∑ j : Fin (spernerQPVarCount n m),
      (spernerQPFinUpperMatrix i j : ℝ) *
        (spernerQPVarValue
          (spernerQPStrictPoint n m (4 * V + 1))
          ((spernerQPVarFinEquiv n m).symm j) : ℝ)) +
        (1 / 4 : ℝ) ≤
      (spernerQPFinUpperBound v rho (4 * V + 1) w i : ℝ) := by
  let row := (spernerQPRowFinEquiv n m).symm i
  have h := spernerQPStrictPoint_real_upper_slack
    v rho w V hV hweighted row
  have hsum :
      (∑ col : SpernerQPVar n m,
        (spernerQPIntegerUpperMatrix row col : ℝ) *
          (spernerQPVarValue
            (spernerQPStrictPoint n m (4 * V + 1)) col : ℝ)) =
      ∑ j : Fin (spernerQPVarCount n m),
        (spernerQPIntegerUpperMatrix row
          ((spernerQPVarFinEquiv n m).symm j) : ℝ) *
          (spernerQPVarValue
            (spernerQPStrictPoint n m (4 * V + 1))
            ((spernerQPVarFinEquiv n m).symm j) : ℝ) := by
    exact Fintype.sum_equiv (spernerQPVarFinEquiv n m)
      _ _ (by intro col; simp)
  rw [hsum] at h
  simpa only [spernerQPFinUpperMatrix, spernerQPFinUpperBound,
    row] using h

/-- Any real vector satisfying the literal FE upper rows lies in the
coordinate box used to normalize the quadratic search. -/
theorem spernerQPRealVector_abs_le_of_rows {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x : SpernerQPVar n m → ℝ)
    (hx : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
        spernerQPRealVectorRowValue row x) :
    ∀ col : SpernerQPVar n m, |x col| ≤ (M₀ : ℝ) := by
  have hxmatrix (row : SpernerQPRow n m) :
      ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
        ∑ col : SpernerQPVar n m,
          (spernerQPRowCoefficient row col : ℝ) * x col := by
    rw [← spernerQPRealVectorRowValue_eq_matrix]
    exact hx row
  have hprojection :=
    spernerQPRealVector_feasible_projection v rho M₀ w x hxmatrix
  intro col
  cases col with
  | xi i =>
      exact hprojection.1.1 i
  | price g =>
      exact hprojection.1.2.1 g
  | positiveXi i =>
      have hlo := hx (.positiveLower i)
      have hhi := hx (.positiveUpper i)
      simp [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRealVectorRowValue] at hlo hhi
      exact abs_le.mpr ⟨by linarith, by linarith⟩

end FairDivision.FE
