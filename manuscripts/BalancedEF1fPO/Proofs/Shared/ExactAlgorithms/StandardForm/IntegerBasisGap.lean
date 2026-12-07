import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Rat.Cast.Defs

/-!
# Determinant part of the computational Pareto gap

The manuscript's LP has `n+1` equality rows and integer coefficients of
bounded size. An optimal basic solution has coordinates given by Cramer's
rule. This module isolates the reusable determinant estimate and the fact
that a positive integer-numerator coordinate cannot be too small. The
existence of an optimal basic solution is a separate LP lemma.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The determinant of a bounded integer matrix is bounded by the usual
factorial-times-power estimate. -/
theorem integerBasis_det_abs_le (k : ℕ)
    (A : Matrix (Fin k) (Fin k) ℤ) (B : ℕ)
    (hentry : ∀ i j, |A i j| ≤ (B : ℤ)) :
    |A.det| ≤ ((k.factorial : ℕ) : ℤ) * (B : ℤ) ^ k := by
  have h := Matrix.det_le (A := A)
    (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ))
    (x := (B : ℤ)) hentry
  simpa using h

/-- A positive Cramer coordinate with integer numerator has a gap governed
only by the upper bound on its nonzero basis determinant. -/
theorem positive_cramer_coordinate_ge
    (d a : ℤ) (x D : ℚ)
    (hd : d ≠ 0) (hx : 0 < x) (hD : 0 < D)
    (hdet : |(d : ℚ)| ≤ D)
    (hcramer : (d : ℚ) * x = (a : ℚ)) :
    1 / D ≤ x := by
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, Int.cast_zero] at hcramer
    exact (mul_ne_zero (by exact_mod_cast hd) (ne_of_gt hx)) hcramer
  have haone : (1 : ℚ) ≤ |(a : ℚ)| := by
    exact_mod_cast (Int.one_le_abs ha)
  have hdeq : |(d : ℚ)| * x = |(a : ℚ)| := by
    rw [← hcramer, abs_mul, abs_of_pos hx]
  have hmul : |(d : ℚ)| * x ≤ D * x :=
    mul_le_mul_of_nonneg_right hdet (le_of_lt hx)
  apply (div_le_iff₀ hD).mpr
  linarith

end FairDivision.FE

namespace FairDivision.FE

/-- Cramer's rule for a rational solution of an integer square system,
written with integer determinants so a subsequent gap bound can use
integrality directly. -/
theorem integer_cramer_eq {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℤ) (b : Fin k → ℤ)
    (x : Fin k → ℚ) (j : Fin k)
    (hdet : A.det ≠ 0)
    (hsolve : (A.map (fun a : ℤ => (a : ℚ))).mulVec x =
      fun i => (b i : ℚ)) :
    (A.det : ℚ) * x j = ((A.updateCol j b).det : ℚ) := by
  let M : Matrix (Fin k) (Fin k) ℚ := A.map (fun a : ℤ => (a : ℚ))
  let bq : Fin k → ℚ := fun i => (b i : ℚ)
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

/-- The denominator gap for a positive coordinate of any rational
solution to a bounded integer square system. -/
theorem positive_integer_basis_coordinate_ge {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℤ) (b : Fin k → ℤ)
    (x : Fin k → ℚ) (j : Fin k) (B : ℕ)
    (hB : 0 < B)
    (hentry : ∀ i l, |A i l| ≤ (B : ℤ))
    (hdet : A.det ≠ 0)
    (hsolve : (A.map (fun a : ℤ => (a : ℚ))).mulVec x =
      fun i => (b i : ℚ))
    (hx : 0 < x j) :
    1 / (((k.factorial : ℕ) : ℚ) * (B : ℚ) ^ k) ≤ x j := by
  have hDpos : (0 : ℚ) <
      (((k.factorial : ℕ) : ℚ) * (B : ℚ) ^ k) := by
    have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
    positivity
  have hbound : |(A.det : ℚ)| ≤
      (((k.factorial : ℕ) : ℚ) * (B : ℚ) ^ k) := by
    exact_mod_cast integerBasis_det_abs_le k A B hentry
  exact positive_cramer_coordinate_ge A.det (A.updateCol j b).det
    (x j) _ hdet hx hDpos hbound
    (integer_cramer_eq A b x j hdet hsolve)

end FairDivision.FE
