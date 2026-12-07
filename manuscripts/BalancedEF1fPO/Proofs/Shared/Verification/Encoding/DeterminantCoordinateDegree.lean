import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Coordinate degree of a determinant

A determinant is linear in each column. If a valuation variable occurs only
in one column and is at most linear in each entry of that column, then the
whole determinant has degree at most one in that variable. This is stronger
than the total-degree bound in the FE manuscript and avoids univariate
root isolation in the few-ties perturbation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Matrix MvPolynomial

/-- A selected square minor vanishes when two selected columns coincide.
This lets the coordinate-degree argument restrict attention to injective
column selectors without changing the zero/nonzero minor family. -/
theorem det_submatrix_eq_zero_of_not_injective_cols
    {r c k : Type*} [Fintype k] [DecidableEq k]
    {R : Type*} [CommRing R]
    (M : Matrix r c R) (rows : k → r) (cols : k → c)
    (hcols : ¬ Function.Injective cols) :
    (M.submatrix rows cols).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hcols
  apply Matrix.det_zero_of_column_eq hne
  intro a
  exact congrArg (M (rows a)) hij

/-- A determinant has degree at most one in a variable confined to one
column. The proof uses Mathlib's sign-free Leibniz expansion `detp`, so no
extra degree estimate for permutation signs is needed. -/
theorem degreeOf_det_le_one_of_one_column
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ ℚ)) (x : σ) (c : ι)
    (hother : ∀ r d, d ≠ c → (M r d).degreeOf x = 0)
    (hcolumn : ∀ r, (M r c).degreeOf x ≤ 1) :
    M.det.degreeOf x ≤ 1 := by
  have hterm (π : Equiv.Perm ι) :
      (∏ r : ι, M r (π r)).degreeOf x ≤ 1 := by
    calc
      (∏ r : ι, M r (π r)).degreeOf x ≤
          ∑ r : ι, (M r (π r)).degreeOf x :=
        MvPolynomial.degreeOf_prod_le x Finset.univ (fun r => M r (π r))
      _ = (M (π.symm c) c).degreeOf x := by
        rw [Finset.sum_eq_single (π.symm c)]
        · simp
        · intro r _ hr
          have hne : π r ≠ c := by
            intro heq
            apply hr
            exact π.injective (by simpa using heq)
          exact hother r (π r) hne
        · simp
      _ ≤ 1 := hcolumn _
  have hdetp (u : ℤˣ) : (M.detp u).degreeOf x ≤ 1 := by
    unfold Matrix.detp
    calc
      (∑ π ∈ Equiv.Perm.ofSign u, ∏ r : ι, M r (π r)).degreeOf x ≤
          (Equiv.Perm.ofSign u).sup
            (fun π => (∏ r : ι, M r (π r)).degreeOf x) :=
        MvPolynomial.degreeOf_sum_le x _ _
      _ ≤ 1 := Finset.sup_le (fun π _ => hterm π)
  rw [Matrix.det_eq_detp_sub_detp]
  exact (MvPolynomial.degreeOf_sub_le x _ _).trans
    (max_le (hdetp 1) (hdetp (-1)))

end FairDivision.FE
