import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormGram
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.GeneralIntegerBasisGap

/-!
# Integer coefficient bound for the selected-column Gram system

If the original equality matrix has `r` rows and entries of absolute value at
most `B`, every selected-column Gram entry has absolute value at most
`r * B^2`. We add one to the bound when applying the positive-coordinate
Cramer estimate, to cover empty and zero-entry cases uniformly.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Integer Gram matrix of a selected column family. -/
def integerRestrictedGram {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ)
    (S : Finset (Fin c)) : Matrix S S ℤ :=
  let C : Matrix (Fin r) S ℤ := A.submatrix id Subtype.val
  C.transpose * C

/-- The selected-column integer Gram matrix casts to the rational Gram matrix. -/
theorem integerRestrictedGram_cast {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (S : Finset (Fin c)) :
    (integerRestrictedGram A S).map (Int.castRingHom ℚ) =
      (standardRestrictedMatrix (A.map (Int.castRingHom ℚ)) S).transpose *
        standardRestrictedMatrix (A.map (Int.castRingHom ℚ)) S := by
  ext j k
  simp [integerRestrictedGram, standardRestrictedMatrix, Matrix.mul_apply,
    Matrix.submatrix_apply]

/-- Integer right-hand side of the selected-column normal equations. -/
def integerRestrictedGramRhs {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (S : Finset (Fin c)) : S → ℤ :=
  (A.submatrix id Subtype.val).transpose.mulVec b

/-- The normal-equation right-hand side casts entrywise. -/
theorem integerRestrictedGramRhs_cast {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (S : Finset (Fin c)) :
    (fun j => (integerRestrictedGramRhs A b S j : ℚ)) =
      (standardRestrictedMatrix (A.map (Int.castRingHom ℚ)) S).transpose.mulVec
        (fun i => (b i : ℚ)) := by
  funext j
  simp [integerRestrictedGramRhs, standardRestrictedMatrix,
    Matrix.mulVec_apply_eq_sum, Matrix.submatrix_apply]

/-- Absolute bound on every entry of an integer selected-column Gram matrix. -/
theorem integerRestrictedGram_entry_abs_le {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ)
    (S : Finset (Fin c)) (B : ℕ)
    (hentry : ∀ i j, |A i j| ≤ (B : ℤ))
    (j k : S) :
    |integerRestrictedGram A S j k| ≤
      (r : ℤ) * (B : ℤ) ^ 2 := by
  classical
  let C : Matrix (Fin r) S ℤ := A.submatrix id Subtype.val
  have hterm (i : Fin r) :
      |C.transpose j i * C i k| ≤ (B : ℤ) ^ 2 := by
    have hj : |C i j| ≤ (B : ℤ) := by
      simpa [C, Matrix.submatrix_apply] using hentry i j.val
    have hk : |C i k| ≤ (B : ℤ) := by
      simpa [C, Matrix.submatrix_apply] using hentry i k.val
    calc
      |C.transpose j i * C i k| = |C i j| * |C i k| := by
        simp [abs_mul]
      _ ≤ (B : ℤ) * |C i k| :=
        mul_le_mul_of_nonneg_right hj (abs_nonneg _)
      _ ≤ (B : ℤ) * (B : ℤ) :=
        mul_le_mul_of_nonneg_left hk (by exact_mod_cast Nat.zero_le B)
      _ = (B : ℤ) ^ 2 := by ring
  calc
    |integerRestrictedGram A S j k| =
        |∑ i : Fin r, C.transpose j i * C i k| := by
          simp [integerRestrictedGram, C, Matrix.mul_apply]
    _ ≤ ∑ i : Fin r, |C.transpose j i * C i k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin r, (B : ℤ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact hterm i
    _ = (r : ℤ) * (B : ℤ) ^ 2 := by simp [mul_comm]

end FairDivision.FE
