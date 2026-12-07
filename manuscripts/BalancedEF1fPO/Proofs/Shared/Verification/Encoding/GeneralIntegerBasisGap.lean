import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.IntegerBasisGap

/-!
# Integer determinant and Cramer gaps on arbitrary finite index types

The selected positive LP columns are indexed by a finite subtype rather than
`Fin k`. These versions of the determinant and Cramer estimates keep that
index type directly, avoiding an artificial reindexing of a Gram square
system. The quantitative bound is parameterized by its actual matrix entry
bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Determinant bound for an integer square matrix on any finite index type. -/
theorem integerBasis_det_abs_le_fintype {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (B : ℕ)
    (hentry : ∀ i j, |A i j| ≤ (B : ℤ)) :
    |A.det| ≤ ((Fintype.card ι).factorial : ℤ) * (B : ℤ) ^ Fintype.card ι := by
  have h := Matrix.det_le (A := A)
    (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ))
    (x := (B : ℤ)) hentry
  simpa using h

/-- Cramer's identity for an integer system on an arbitrary finite index. -/
theorem integer_cramer_eq_fintype {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (b : ι → ℤ)
    (x : ι → ℚ) (j : ι)
    (hdet : A.det ≠ 0)
    (hsolve : (A.map (fun a : ℤ => (a : ℚ))).mulVec x =
      fun i => (b i : ℚ)) :
    (A.det : ℚ) * x j = ((A.updateCol j b).det : ℚ) := by
  let M : Matrix ι ι ℚ := A.map (fun a : ℤ => (a : ℚ))
  let bq : ι → ℚ := fun i => (b i : ℚ)
  have hMdet : M.det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_of_det_ne_zero hMdet
  have hscaled : M.mulVec (M.det • x) = M.det • bq := by
    rw [Matrix.mulVec_smul, hsolve]
  have heq : M.det • x = M.cramer bq :=
    hinj (hscaled.trans (M.mulVec_cramer bq).symm)
  have hj := congrFun heq j
  have hupdate : M.updateCol j bq =
      (A.updateCol j b).map (fun a : ℤ => (a : ℚ)) := by
    ext i l
    simp [M, bq, Matrix.updateCol_apply, Matrix.map_apply]
  rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, hupdate,
    ← Int.cast_det, ← Int.cast_det] at hj
  exact hj

/-- Positive coordinates of bounded integer square systems have a uniform
rational gap, independent of the particular right-hand side. -/
theorem positive_integer_basis_coordinate_ge_fintype {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (b : ι → ℤ)
    (x : ι → ℚ) (j : ι) (B : ℕ)
    (hB : 0 < B)
    (hentry : ∀ i l, |A i l| ≤ (B : ℤ))
    (hdet : A.det ≠ 0)
    (hsolve : (A.map (fun a : ℤ => (a : ℚ))).mulVec x =
      fun i => (b i : ℚ))
    (hx : 0 < x j) :
    1 / (((Fintype.card ι).factorial : ℚ) *
      (B : ℚ) ^ Fintype.card ι) ≤ x j := by
  have hDpos : (0 : ℚ) <
      (((Fintype.card ι).factorial : ℚ) *
        (B : ℚ) ^ Fintype.card ι) := by
    have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
    positivity
  have hbound : |(A.det : ℚ)| ≤
      (((Fintype.card ι).factorial : ℚ) *
        (B : ℚ) ^ Fintype.card ι) := by
    exact_mod_cast integerBasis_det_abs_le_fintype A B hentry
  exact positive_cramer_coordinate_ge A.det (A.updateCol j b).det
    (x j) _ hdet hx hDpos hbound
    (integer_cramer_eq_fintype A b x j hdet hsolve)

end FairDivision.FE
