import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormLP

/-!
# Restricting a basic standard-form LP to positive columns

This bridge packages the positive-support columns as a finite rectangular
matrix. The eventual Gram square system has dimension at most the equality
row count. It avoids a full-row minor selection, at the cost of a larger
integer coefficient bound. The denominator theorem remains separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Matrix formed by a selected finite set of columns. -/
def standardRestrictedMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin c)) : Matrix (Fin r) S ℚ :=
  A.submatrix id Subtype.val

/-- Extension of a restricted vector by zero outside its selected columns. -/
def standardExtendZero {c : ℕ}
    (S : Finset (Fin c)) (z : S → ℚ) : Fin c → ℚ :=
  fun j => if h : j ∈ S then z ⟨j, h⟩ else 0

/-- Matrix multiplication by selected columns agrees with multiplication by
the zero-extended vector. -/
theorem standardRestricted_mulVec {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin c)) (z : S → ℚ) :
    A.mulVec (standardExtendZero S z) =
      (standardRestrictedMatrix A S).mulVec z := by
  classical
  ext i
  simpa [Matrix.mulVec_apply_eq_sum, standardExtendZero,
    standardRestrictedMatrix, mul_ite] using
    (Finset.sum_attach_eq_sum_dite S
      (fun j : S => A i j.val * z j)).symm


/-- A nonnegative vector is the zero extension of its positive coordinates. -/
theorem standardExtendZero_positiveSupport {c : ℕ}
    (x : Fin c → ℚ) (hx : ∀ j, 0 ≤ x j) :
    standardExtendZero (standardPositiveSupport x)
      (fun j => x j.val) = x := by
  funext j
  by_cases hj : 0 < x j
  · simp [standardExtendZero, standardPositiveSupport, hj]
  · have hz : x j = 0 := le_antisymm (le_of_not_gt hj) (hx j)
    simp [standardExtendZero, standardPositiveSupport, hj, hz]

/-- A basic solution makes the selected-column matrix injective. -/
theorem basic_restricted_mulVec_injective {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (x : Fin c → ℚ)
    (hbasic : IsBasicStandardSolution A x) :
    Function.Injective
      (standardRestrictedMatrix A (standardPositiveSupport x)).mulVec := by
  classical
  let S := standardPositiveSupport x
  let B := standardRestrictedMatrix A S
  have hker (z : S → ℚ) (hz : B.mulVec z = 0) : z = 0 := by
    have hfull : A.mulVec (standardExtendZero S z) = 0 := by
      rw [standardRestricted_mulVec]
      exact hz
    have hsupp : ∀ j, x j = 0 → standardExtendZero S z j = 0 := by
      intro j hj
      simp [standardExtendZero, S, standardPositiveSupport, hj]
    have hzero := hbasic (standardExtendZero S z) hfull hsupp
    funext j
    have hj := congrFun hzero j.val
    simpa [standardExtendZero, j.property] using hj
  intro z w hzw
  have hdiff : B.mulVec (z - w) = 0 := by
    rw [Matrix.mulVec_sub, hzw, sub_self]
  exact sub_eq_zero.mp (hker (z - w) hdiff)

/-- A basic solution has at most one positive column per equality row. -/
theorem basic_positiveSupport_card_le_rows {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (x : Fin c → ℚ)
    (hbasic : IsBasicStandardSolution A x) :
    (standardPositiveSupport x).card ≤ r := by
  classical
  let S := standardPositiveSupport x
  let B := standardRestrictedMatrix A S
  have hLI : LinearIndependent ℚ B.col :=
    Matrix.mulVec_injective_iff.mp
      (basic_restricted_mulVec_injective A x hbasic)
  have hcard := hLI.fintype_card_le_finrank
  simpa [S, Module.finrank_fin_fun] using hcard

/-- The selected-column Gram matrix is nonsingular over the rationals. -/
theorem basic_restricted_gram_det_ne_zero {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (x : Fin c → ℚ)
    (hbasic : IsBasicStandardSolution A x) :
    let B := standardRestrictedMatrix A (standardPositiveSupport x)
    (B.transpose * B).det ≠ 0 := by
  classical
  let B := standardRestrictedMatrix A (standardPositiveSupport x)
  have hBinj : Function.Injective B.mulVec :=
    basic_restricted_mulVec_injective A x hbasic
  have hkerB : LinearMap.ker B.mulVecLin = ⊥ := by
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro z hz
    apply hBinj
    simpa using hz
  have hkerG : LinearMap.ker (B.transpose * B).mulVecLin = ⊥ := by
    rw [Matrix.ker_mulVecLin_transpose_mul_self]
    exact hkerB
  have hGinj : Function.Injective (B.transpose * B).mulVec := by
    intro z w hzw
    apply sub_eq_zero.mp
    apply Matrix.ker_mulVecLin_eq_bot_iff.mp hkerG
    rw [Matrix.mulVec_sub, hzw, sub_self]
  have hLI : LinearIndependent ℚ (B.transpose * B).col :=
    Matrix.mulVec_injective_iff.mp hGinj
  exact Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col hLI)

end FairDivision.FE
