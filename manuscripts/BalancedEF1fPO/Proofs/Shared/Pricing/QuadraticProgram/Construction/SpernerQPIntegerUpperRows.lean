import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPRealVector
import Mathlib.Data.Rat.Floor

/-!
# Integer upper-inequality rows for the literal FE QP

The manuscript writes each dual and box inequality in lower-bound form.
The imported rational ellipsoid search accepts integer-coefficient rows in
upper-bound form. Every FE QP row coefficient is -1, 0, or 1, so rational
floor gives an exact integer coefficient. Negating the row converts its
direction without changing the feasible set.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace FairDivision.FE

/-- Exact integer upper-bound matrix for the FE selected-price QP. -/
def spernerQPIntegerUpperMatrix {n m : ℕ} :
    Matrix (SpernerQPRow n m) (SpernerQPVar n m) ℤ :=
  fun row col => -(spernerQPRowCoefficient row col).floor

/-- Exact rational upper bound for one negated FE QP row. -/
def spernerQPIntegerUpperBound {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (row : SpernerQPRow n m) : ℚ :=
  - (spernerQPRhs v rho M₀ row).eval w

/-- Every fixed FE QP matrix entry is exactly its integer floor. -/
theorem spernerQPRowCoefficient_floor {n m : ℕ}
    (row : SpernerQPRow n m) (col : SpernerQPVar n m) :
    ((spernerQPRowCoefficient row col).floor : ℚ) =
      spernerQPRowCoefficient row col := by
  cases row <;> cases col <;>
    simp only [spernerQPRowCoefficient] <;>
    (try split_ifs) <;> norm_num [Rat.floor_def]

/-- The integer upper row is the negative of the manuscript's real row. -/
theorem spernerQPIntegerUpperMatrix_real_row {n m : ℕ}
    (row : SpernerQPRow n m)
    (x : SpernerQPVar n m → ℝ) :
    (∑ col : SpernerQPVar n m,
      (spernerQPIntegerUpperMatrix row col : ℝ) * x col) =
      -spernerQPRealVectorRowValue row x := by
  rw [spernerQPRealVectorRowValue_eq_matrix]
  simp only [spernerQPIntegerUpperMatrix, Int.cast_neg]
  have hcast (col : SpernerQPVar n m) :
      (((spernerQPRowCoefficient row col).floor : ℤ) : ℝ) =
        (spernerQPRowCoefficient row col : ℝ) := by
    exact_mod_cast spernerQPRowCoefficient_floor row col
  simp_rw [hcast, neg_mul, Finset.sum_neg_distrib]

/-- Integer upper rows encode exactly the same real FE QP feasible set. -/
theorem spernerQPIntegerUpperMatrix_real_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x : SpernerQPVar n m → ℝ) :
    (∀ row : SpernerQPRow n m,
      (∑ col : SpernerQPVar n m,
        (spernerQPIntegerUpperMatrix row col : ℝ) * x col) ≤
        (spernerQPIntegerUpperBound v rho M₀ w row : ℝ)) ↔
      (∀ row : SpernerQPRow n m,
        ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
          spernerQPRealVectorRowValue row x) := by
  simp only [spernerQPIntegerUpperMatrix_real_row,
    spernerQPIntegerUpperBound, Rat.cast_neg, neg_le_neg_iff]

end FairDivision.FE
