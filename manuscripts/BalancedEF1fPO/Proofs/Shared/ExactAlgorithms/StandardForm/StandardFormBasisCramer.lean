import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormFeasibleBasis
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormCramer
import Mathlib.Data.Finset.Sort

/-!
# Deterministic square candidate for a selected full column basis

The increasing order of a finite column set identifies it with `Fin r`.
This makes its square matrix and Cramer candidate computable, without
choosing an arbitrary equivalence or using a noncomputable matrix inverse.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Reindex the selected columns increasingly to form a square matrix. -/
def standardBasisSquare {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin c)) (hcard : S.card = r) :
    Matrix (Fin r) (Fin r) ℚ :=
  (standardRestrictedMatrix A S).submatrix id
    (S.orderIsoOfFin hcard).toEquiv

/-- Extend the square Cramer candidate back to the selected column set. -/
def standardBasisCramerCandidate {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin c)) (hcard : S.card = r) : S → ℚ :=
  fun j => rationalCramerCandidate (standardBasisSquare A S hcard) b
    ((S.orderIsoOfFin hcard).symm j)

/-- Any feasible vector on an independent full basis is exactly its Cramer
candidate. -/
theorem standardBasisCramerCandidate_eq_of_feasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin c)) (hcard : S.card = r)
    (hLI : LinearIndependent ℚ (standardRestrictedMatrix A S).col)
    (z : S → ℚ)
    (hz : (standardRestrictedMatrix A S).mulVec z = b) :
    standardBasisCramerCandidate A b S hcard = z := by
  let e : Fin r ≃ S := (S.orderIsoOfFin hcard).toEquiv
  let B : Matrix (Fin r) (Fin r) ℚ := standardBasisSquare A S hcard
  have hcol : B.col = (standardRestrictedMatrix A S).col ∘ e := by
    funext j i
    rfl
  have hLIB : LinearIndependent ℚ B.col := by
    rw [hcol]
    exact hLI.comp e e.injective
  have hdet : B.det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp
      (Matrix.Nonsingular.of_linearIndependent_col hLIB)
  have hBz : B.mulVec (z ∘ e) = b := by
    change ((standardRestrictedMatrix A S).submatrix id e).mulVec
      (z ∘ e) = b
    rw [Matrix.submatrix_mulVec_equiv]
    simpa [Function.comp_def] using hz
  have hcramer := rationalCramerCandidate_eq_of_mulVec
    B b (z ∘ e) hdet hBz
  funext j
  have hj := congrFun hcramer (e.symm j)
  simpa [standardBasisCramerCandidate, B, e] using hj

end FairDivision.FE
