import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPFiniteRows

/-!
# Fin-indexed integer upper rows for the FE quadratic program

The rectangular RAM solver reads a `Fin`-indexed integer matrix and rational
upper bound. This adapter reindexes the compiled manuscript row matrix and
variable ordering without changing any inequality or objective coefficient.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace FairDivision.FE

/-- Count of QP coordinate columns in the fixed potential-price-positive order. -/
def spernerQPVarCount (n m : ℕ) : ℕ := n + (m + n)

/-- Exact integer matrix consumed by the generic Fin-indexed RAM QP search. -/
def spernerQPFinUpperMatrix {n m : ℕ} :
    Matrix (Fin (spernerQPRowCount n m)) (Fin (spernerQPVarCount n m)) ℤ :=
  fun i j => spernerQPIntegerUpperMatrix
    ((spernerQPRowFinEquiv n m).symm i)
    ((spernerQPVarFinEquiv n m).symm j)

/-- Exact rational upper bound in the same fixed row order. -/
def spernerQPFinUpperBound {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ) (w : Fin n → ℚ) :
    Fin (spernerQPRowCount n m) → ℚ :=
  fun i => spernerQPIntegerUpperBound v rho M₀ w
    ((spernerQPRowFinEquiv n m).symm i)

/-- The coefficient of `x_j²` in the objective `q_j*x_j²+c_j*x_j`. -/
def spernerQPFinQuadratic {n m : ℕ} (lam : ℚ) :
    Fin (spernerQPVarCount n m) → ℚ :=
  fun j => spernerQPQuadratic lam ((spernerQPVarFinEquiv n m).symm j) / 2

/-- The coefficient of `x_j` in the same objective. -/
def spernerQPFinLinear {n m : ℕ} :
    Fin (spernerQPVarCount n m) → ℚ :=
  fun j => spernerQPLinear ((spernerQPVarFinEquiv n m).symm j)

@[simp] theorem spernerQPFinUpperMatrix_encode {n m : ℕ}
    (row : SpernerQPRow n m) (col : SpernerQPVar n m) :
    spernerQPFinUpperMatrix
      ((spernerQPRowFinEquiv n m) row)
      ((spernerQPVarFinEquiv n m) col) =
        spernerQPIntegerUpperMatrix row col := by
  simp [spernerQPFinUpperMatrix, spernerQPVarCount]

@[simp] theorem spernerQPFinUpperBound_encode {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ) (w : Fin n → ℚ)
    (row : SpernerQPRow n m) :
    spernerQPFinUpperBound v rho M₀ w
      ((spernerQPRowFinEquiv n m) row) =
        spernerQPIntegerUpperBound v rho M₀ w row := by
  simp [spernerQPFinUpperBound]

/-- The Fin-indexed upper inequalities are exactly the literal FE QP
inequalities after reindexing the unknown vector. -/
theorem spernerQPFinUpperMatrix_real_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ) (w : Fin n → ℚ)
    (x : SpernerQPVar n m → ℝ) :
    (∀ i : Fin (spernerQPRowCount n m),
      (∑ j : Fin (spernerQPVarCount n m),
        (spernerQPFinUpperMatrix i j : ℝ) *
          x ((spernerQPVarFinEquiv n m).symm j)) ≤
        (spernerQPFinUpperBound v rho M₀ w i : ℝ)) ↔
      (∀ row : SpernerQPRow n m,
        ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
          spernerQPRealVectorRowValue row x) := by
  have hsum (row : SpernerQPRow n m) :
      (∑ j : Fin (spernerQPVarCount n m),
        (spernerQPFinUpperMatrix
          ((spernerQPRowFinEquiv n m) row) j : ℝ) *
          x ((spernerQPVarFinEquiv n m).symm j)) =
        ∑ col : SpernerQPVar n m,
          (spernerQPIntegerUpperMatrix row col : ℝ) * x col := by
    simp only [spernerQPFinUpperMatrix, Equiv.symm_apply_apply]
    exact (spernerQPVar_sum_fin
      (fun col : SpernerQPVar n m =>
        (spernerQPIntegerUpperMatrix row col : ℝ) * x col)).symm
  rw [← spernerQPIntegerUpperMatrix_real_feasible v rho M₀ w x]
  constructor
  · intro h row
    have hi := h ((spernerQPRowFinEquiv n m) row)
    rw [hsum row] at hi
    simpa [spernerQPFinUpperBound] using hi
  · intro h i
    let row := (spernerQPRowFinEquiv n m).symm i
    have hi := h row
    have hrow : (spernerQPRowFinEquiv n m) row = i := by
      simp [row]
    have hs := hsum row
    rw [hrow] at hs
    rw [← hs] at hi
    simpa [spernerQPFinUpperBound, row] using hi

/-- The generic diagonal objective reindexed by the variable Fin equivalence
is exactly the manuscript's selected-price objective. -/
theorem spernerQPFinObjective_eq {n m : ℕ}
    (lam : ℚ) (y : SpernerRationalQPPoint n m) :
    (∑ j : Fin (spernerQPVarCount n m),
      (spernerQPFinQuadratic lam j *
          (spernerQPVarValue y ((spernerQPVarFinEquiv n m).symm j)) ^ 2 +
        spernerQPFinLinear j *
          spernerQPVarValue y ((spernerQPVarFinEquiv n m).symm j))) =
      spernerRationalQPObjective lam y := by
  calc
    (∑ j : Fin (spernerQPVarCount n m),
      (spernerQPFinQuadratic lam j *
          (spernerQPVarValue y ((spernerQPVarFinEquiv n m).symm j)) ^ 2 +
        spernerQPFinLinear j *
          spernerQPVarValue y ((spernerQPVarFinEquiv n m).symm j))) =
        spernerQPMatrixObjective lam y := by
          rw [spernerQPMatrixObjective, spernerQPVar_sum_fin]
          apply Finset.sum_congr rfl
          intro j _
          simp only [spernerQPFinQuadratic, spernerQPFinLinear]
          ring
    _ = spernerRationalQPObjective lam y :=
      spernerQPMatrixObjective_eq lam y

end FairDivision.FE
