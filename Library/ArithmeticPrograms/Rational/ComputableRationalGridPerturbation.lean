import ArithmeticPrograms.Rational.ComputableFamilyGridCorrectness

/-!
# Nearby executable sparse-polynomial perturbation

The returned valuation table is computed by the sparse coordinate scan.
Its mathematical correctness and family-predicate count follow from the
explicit rational grids. Coefficient size and bit-operation cost remain
separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Run the executable sparse scan on the rational affine grid around `v`. -/
def sparseNearbyRationalGridScan {n : ℕ} {ι : Type*}
    (I : List ι) (P : ι → CPoly.CMvPolynomial n ℚ)
    (v : Fin n → ℚ) (η : ℚ) (d : ℕ) :
    Nat × Option (Fin n → ℚ) :=
  sparseFamilyCoordinatewiseScan n I P
    (nearbyRationalGrid v η (d * I.length + 1))

/-- The sparse scan returns a nearby table avoiding every listed nonzero
polynomial, with an explicit bound on family-predicate invocations. -/
theorem sparseNearbyRationalGridScan_success {n : ℕ} {ι : Type*}
    [DecidableEq ι] (I : List ι)
    (P : ι → CPoly.CMvPolynomial n ℚ)
    (hP : ∀ j ∈ I, CPoly.fromCMvPolynomial (P j) ≠ 0)
    (v : Fin n → ℚ) (η : ℚ) (hη : 0 < η)
    (d : ℕ)
    (hdeg : ∀ j ∈ I, ∀ k,
      (CPoly.fromCMvPolynomial (P j)).degreeOf k ≤ d) :
    ∃ w : Fin n → ℚ,
      (sparseNearbyRationalGridScan I P v η d).2 = some w ∧
      (∀ k, |w k - v k| ≤ η) ∧
      (∀ j ∈ I, (P j).eval w ≠ 0) ∧
      (sparseNearbyRationalGridScan I P v η d).1 ≤
        n * (d * I.length + 1) := by
  let Q : ℕ := d * I.length + 1
  have hQ : 0 < Q := by simp [Q]
  have hsize : ∀ k : Fin n,
      d * I.length < (nearbyRationalGrid v η Q k).card := by
    intro k
    rw [nearbyRationalGrid_card v η hη Q hQ k]
    exact Nat.lt_succ_self _
  obtain ⟨w, hwScan, hwGrid, hwNonzero⟩ :=
    sparseFamilyCoordinatewiseScan_success n I P hP d hdeg
      (nearbyRationalGrid v η Q) hsize
  refine ⟨w, hwScan, ?_, hwNonzero, ?_⟩
  · intro k
    exact nearbyRationalGrid_abs_sub_le v η hη.le Q hQ k (w k) (hwGrid k)
  · have hcount := sparseFamilyCoordinatewiseScan_tests_le_sum n I P
      (nearbyRationalGrid v η Q)
    simpa [sparseNearbyRationalGridScan, Q,
      nearbyRationalGrid_card v η hη Q hQ,
      Finset.sum_const, Fintype.card_fin, Nat.mul_comm] using hcount

end FairDivision.FE
