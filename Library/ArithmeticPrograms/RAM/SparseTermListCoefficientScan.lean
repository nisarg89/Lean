import ArithmeticPrograms.RAM.SparseTermListArithmetic
import Lax109476Proofs.RationalArithmeticBounds

/-!
# Counted coefficient lookup in a possibly duplicated sparse term list

A determinant's raw Leibniz list need not combine equal monomials. Looking
up one coefficient therefore scans the whole list and adds matching rational
terms. This module proves exact polynomial semantics and an input-derived
shared-denominator bound for every scan prefix. It counts comparisons and
rational additions, but the monomial equality test and RAM list traversal
still require a machine implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- One pass over the raw term list, accumulating a coefficient and exact
high-level operation counts. -/
def countedSparseCoefficient {d : ℕ} (key : Fin d →₀ ℕ) :
    List (SparseTerm d) → ℚ × ℕ × ℕ
  | [] => (0, 0, 0)
  | t :: rest =>
      let tail := countedSparseCoefficient key rest
      if t.1 = key then
        (t.2 + tail.1, tail.2.1 + 1, tail.2.2 + 1)
      else
        (tail.1, tail.2.1 + 1, tail.2.2)

/-- The scan computes the exact coefficient, including cancellation among
duplicate monomials. -/
theorem countedSparseCoefficient_value {d : ℕ}
    (key : Fin d →₀ ℕ) (xs : List (SparseTerm d)) :
    (countedSparseCoefficient key xs).1 =
      (sparseTermListValue xs).coeff key := by
  induction xs with
  | nil => simp [countedSparseCoefficient, sparseTermListValue]
  | cons t rest ih =>
      by_cases h : t.1 = key
      · simp [countedSparseCoefficient, sparseTermListValue,
          MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
          h, ih]
      · simp [countedSparseCoefficient, sparseTermListValue,
          MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
          h, ih]

/-- If no input term has the requested full monomial key, its
aggregated coefficient vanishes. -/
theorem countedSparseCoefficient_zero_of_no_key {d : ℕ}
    (xs : List (SparseTerm d)) (key : Fin d →₀ ℕ)
    (hno : ∀ t ∈ xs, t.1 ≠ key) :
    (countedSparseCoefficient key xs).1 = 0 := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
      have ht : t.1 ≠ key := hno t (by simp)
      have hrest : ∀ u ∈ rest, u.1 ≠ key := by
        intro u hu
        exact hno u (by simp [hu])
      simp [countedSparseCoefficient, ht, ih hrest]

/-- Every stored term is inspected exactly once. -/
theorem countedSparseCoefficient_comparisons {d : ℕ}
    (key : Fin d →₀ ℕ) (xs : List (SparseTerm d)) :
    (countedSparseCoefficient key xs).2.1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
      by_cases h : t.1 = key <;>
        simp [countedSparseCoefficient, h, ih]

/-- At most one rational addition is performed per input term. -/
theorem countedSparseCoefficient_additions_le {d : ℕ}
    (key : Fin d →₀ ℕ) (xs : List (SparseTerm d)) :
    (countedSparseCoefficient key xs).2.2 ≤ xs.length := by
  induction xs with
  | nil => simp [countedSparseCoefficient]
  | cons t rest ih =>
      by_cases h : t.1 = key <;>
        simp only [countedSparseCoefficient, h, ↓reduceIte,
          List.length_cons] <;> omega

/-- Every raw term has a common positive denominator and a bounded integer
numerator. This representation is preserved by the coefficient scan. -/
def SparseTermCommonDenom {d : ℕ}
    (xs : List (SparseTerm d)) (D A : ℕ) : Prop :=
  ∀ t ∈ xs, ∃ z : ℤ,
    t.2 = (z : ℚ) / (D : ℚ) ∧ z.natAbs ≤ A

/-- The exact scan accumulator has a shared denominator and a numerator
bound linear in the number of inspected terms. -/
theorem countedSparseCoefficient_commonDenom {d : ℕ}
    (key : Fin d →₀ ℕ) (xs : List (SparseTerm d))
    (D A : ℕ) (h : SparseTermCommonDenom xs D A) :
    ∃ z : ℤ,
      (countedSparseCoefficient key xs).1 = (z : ℚ) / (D : ℚ) ∧
      z.natAbs ≤ xs.length * A := by
  induction xs with
  | nil =>
      exact ⟨0, by simp [countedSparseCoefficient], by simp⟩
  | cons t rest ih =>
      obtain ⟨zt, hzt, hAt⟩ := h t (by simp)
      have hrest : SparseTermCommonDenom rest D A := by
        intro u hu
        exact h u (by simp [hu])
      obtain ⟨zr, hzr, hAr⟩ := ih hrest
      by_cases heq : t.1 = key
      · refine ⟨zt + zr, ?_, ?_⟩
        · simp only [countedSparseCoefficient, heq, ↓reduceIte]
          rw [hzt, hzr]
          push_cast
          ring
        · have hsum := Int.natAbs_add_le zt zr
          simp only [List.length_cons, Nat.succ_mul]
          omega
      · refine ⟨zr, ?_, ?_⟩
        · simpa only [countedSparseCoefficient, heq, ↓reduceIte]
            using hzr
        · simp only [List.length_cons, Nat.succ_mul]
          omega

/-- The reduced rational returned by the scan has polynomial binary height
whenever the common-denominator input cap has polynomial binary height. -/
theorem countedSparseCoefficient_height {d : ℕ}
    (key : Fin d →₀ ℕ) (xs : List (SparseTerm d))
    (D A : ℕ) (hD : 0 < D)
    (h : SparseTermCommonDenom xs D A) :
    Lax109476Proofs.RationalArithmeticBounds.Height
      (countedSparseCoefficient key xs).1
      (max (xs.length * A) D) := by
  obtain ⟨z, hz, hA⟩ := countedSparseCoefficient_commonDenom
    key xs D A h
  have hDint : (D : ℤ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hD
  have hratio := Lax109476Proofs.DeterminantBounds.integer_ratio_num_den_bound
    z (D : ℤ) hDint
  rw [hz]
  exact ⟨hratio.1.trans (hA.trans (le_max_left _ _)),
    hratio.2.trans (by simpa only [Int.natAbs_natCast] using
      (le_max_right (xs.length * A) D))⟩

end FairDivision.FE
