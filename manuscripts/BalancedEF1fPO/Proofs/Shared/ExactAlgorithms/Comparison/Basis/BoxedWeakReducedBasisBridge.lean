import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedWeakReducedSound

/-!
# Row-sign bridge for reduced boxed bases

Negating the upper-bound equations changes their `+I` slack block to
`-I`. The selected matrix then has the exact algebraic form covered by
`reducedWeakSlack_det_ne_zero` and `reducedWeakSlack_solution`.
-/

set_option autoImplicit false

namespace FairDivision.FE

private theorem boxedBasisSplitEquiv_symm_inl {r c : ℕ}
    (S : Finset (Fin (c + (r + c))))
    (v : boxedBasisVariableColumns S) :
    ((boxedBasisSplitEquiv S).symm (.inl v)).val =
      (boxedWeakColumnFinEquiv r c).symm (.inl v.val) := by
  rfl

private theorem boxedBasisSplitEquiv_symm_inr {r c : ℕ}
    (S : Finset (Fin (c + (r + c))))
    (l : boxedBasisSlackRows S) :
    ((boxedBasisSplitEquiv S).symm (.inr l)).val =
      (boxedWeakColumnFinEquiv r c).symm (.inr l.val) := by
  rfl

/-- The selected original boxed matrix in structured row and column
coordinates. -/
def boxedSelectedSourceMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin (c + (r + c)))) :
    Matrix (Fin r ⊕ Fin c)
      (boxedBasisVariableColumns S ⊕ boxedBasisSlackRows S) ℚ :=
  (standardRestrictedMatrix (boxedWeakFinMatrix A) S).submatrix
    (boxedWeakRowFinEquiv r c).symm (boxedBasisSplitEquiv S).symm

/-- The selected boxed matrix is the uniform negative-slack matrix,
with upper rows multiplied by `-1`. -/
theorem boxedSelectedSourceMatrix_eq_rowScaled {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin (c + (r + c))))
    (row : Fin r ⊕ Fin c)
    (col : boxedBasisVariableColumns S ⊕ boxedBasisSlackRows S) :
    boxedSelectedSourceMatrix A S row col =
      boxedRowMultiplier row *
        selectedWeakSlackMatrix
          (boxedSelectedVariableMatrix A (boxedBasisVariableColumns S))
          (boxedBasisSlackRows S) row col := by
  cases row with
  | inl i =>
      cases col with
      | inl v =>
          simp [boxedSelectedSourceMatrix, standardRestrictedMatrix,
            boxedWeakFinMatrix, boxedBasisSplitEquiv_symm_inl,
            boxedWeakRowFinEquiv, boxedSelectedVariableMatrix,
            boxedReducedVariableMatrix, boxedRowMultiplier,
            selectedWeakSlackMatrix, boxedWeakSlackMatrix]
      | inr l =>
          rcases l with ⟨j | j, hj⟩ <;>
            simp [boxedSelectedSourceMatrix, standardRestrictedMatrix,
            boxedWeakFinMatrix, boxedBasisSplitEquiv_symm_inr,
            boxedWeakRowFinEquiv, boxedSelectedVariableMatrix,
            boxedReducedVariableMatrix, boxedRowMultiplier,
            selectedWeakSlackMatrix, boxedWeakSlackMatrix]
  | inr i =>
      cases col with
      | inl v =>
          simp [boxedSelectedSourceMatrix, standardRestrictedMatrix,
            boxedWeakFinMatrix, boxedBasisSplitEquiv_symm_inl,
            boxedWeakRowFinEquiv, boxedSelectedVariableMatrix,
            boxedReducedVariableMatrix, boxedRowMultiplier,
            selectedWeakSlackMatrix, boxedWeakSlackMatrix]
      | inr l =>
          rcases l with ⟨j | j, hj⟩ <;>
            simp [boxedSelectedSourceMatrix, standardRestrictedMatrix,
            boxedWeakFinMatrix, boxedBasisSplitEquiv_symm_inr,
            boxedWeakRowFinEquiv, boxedSelectedVariableMatrix,
            boxedReducedVariableMatrix, boxedRowMultiplier,
            selectedWeakSlackMatrix, boxedWeakSlackMatrix]

/-- Row scaling commutes with the selected matrix-vector product. -/
theorem boxedSelectedSourceMatrix_mulVec {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin (c + (r + c))))
    (z : boxedBasisVariableColumns S ⊕ boxedBasisSlackRows S → ℚ)
    (row : Fin r ⊕ Fin c) :
    (boxedSelectedSourceMatrix A S).mulVec z row =
      boxedRowMultiplier row *
        (selectedWeakSlackMatrix
          (boxedSelectedVariableMatrix A (boxedBasisVariableColumns S))
          (boxedBasisSlackRows S)).mulVec z row := by
  simp only [Matrix.mulVec_apply_eq_sum]
  simp_rw [boxedSelectedSourceMatrix_eq_rowScaled]
  rw [Finset.mul_sum]
  simp_rw [mul_assoc]

/-- Row sign change preserves injectivity of a selected full basis. -/
theorem boxedSelectedSigned_mulVec_injective {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin (c + (r + c))))
    (hLI : LinearIndependent ℚ
      (standardRestrictedMatrix (boxedWeakFinMatrix A) S).col) :
    Function.Injective
      (selectedWeakSlackMatrix
        (boxedSelectedVariableMatrix A (boxedBasisVariableColumns S))
        (boxedBasisSlackRows S)).mulVec := by
  let N := selectedWeakSlackMatrix
    (boxedSelectedVariableMatrix A (boxedBasisVariableColumns S))
    (boxedBasisSlackRows S)
  let M := standardRestrictedMatrix (boxedWeakFinMatrix A) S
  let e := boxedBasisSplitEquiv S
  intro x y hxy
  have hsource : (boxedSelectedSourceMatrix A S).mulVec x =
      (boxedSelectedSourceMatrix A S).mulVec y := by
    funext row
    rw [boxedSelectedSourceMatrix_mulVec A S x row,
      boxedSelectedSourceMatrix_mulVec A S y row, congrFun hxy row]
  have hM : M.mulVec (x ∘ e) = M.mulVec (y ∘ e) := by
    funext row
    have h := congrFun hsource (boxedWeakRowFinEquiv r c row)
    simpa [boxedSelectedSourceMatrix, M, e,
      Matrix.submatrix_mulVec_equiv, Function.comp_def] using h
  have heq := (Matrix.mulVec_injective_iff.mpr hLI) hM
  funext col
  have h := congrFun heq (e.symm col)
  simpa [e] using h

/-- Any independent full boxed basis leaves a nonsingular reduced square
of order at most `c`. -/
theorem boxedReducedSquare_det_ne_zero {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin (c + (r + c)))) (hcard : S.card = r + c)
    (hLI : LinearIndependent ℚ
      (standardRestrictedMatrix (boxedWeakFinMatrix A) S).col) :
    (boxedReducedSquare A S hcard).det ≠ 0 := by
  exact reducedWeakSlack_det_ne_zero
    (boxedSelectedVariableMatrix A (boxedBasisVariableColumns S))
    (boxedBasisSlackRows S) (boxedBasisReducedOrderEquiv S hcard)
    (boxedSelectedSigned_mulVec_injective A S hLI)

end FairDivision.FE
