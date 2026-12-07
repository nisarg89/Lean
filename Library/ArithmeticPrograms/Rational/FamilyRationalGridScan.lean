import ArithmeticPrograms.Rational.FamilyCoordinatewiseGridScan

/-!
# Counted nearby rational grid search

This packages the direct family-wise coordinate scan with the affine grid
around an input valuation table. The theorem certifies the returned table,
its perturbation radius, and a bound on family-predicate invocations. It does
not assert a bit-operation bound for each predicate or an input encoding.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The rational affine image of the positive integer grid in each coordinate. -/
def nearbyRationalGrid {n : ℕ} (v : Fin n → ℚ) (η : ℚ)
    (Q : ℕ) (k : Fin n) : Finset ℚ :=
  (positiveIntegerGrid Q).image (fun x => v k + η * x / Q)

/-- Each affine grid has the intended cardinality when the radius is
strictly positive and the grid length is positive. -/
theorem nearbyRationalGrid_card {n : ℕ} (v : Fin n → ℚ)
    (η : ℚ) (hη : 0 < η) (Q : ℕ) (hQ : 0 < Q) (k : Fin n) :
    (nearbyRationalGrid v η Q k).card = Q := by
  classical
  have hQrat : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hinj : Function.Injective (fun x : ℚ => v k + η * x / Q) := by
    intro x y h
    have hdiv : η * x / Q = η * y / Q := add_left_cancel h
    have hmul : η * x = η * y :=
      (div_left_inj' (ne_of_gt hQrat)).mp hdiv
    exact mul_left_cancel₀ (ne_of_gt hη) hmul
  unfold nearbyRationalGrid
  rw [Finset.card_image_of_injective _ hinj, card_positiveIntegerGrid]

/-- A point returned from the affine coordinate grid lies within the
prescribed rational perturbation radius. -/
theorem nearbyRationalGrid_abs_sub_le {n : ℕ} (v : Fin n → ℚ)
    (η : ℚ) (hη : 0 ≤ η) (Q : ℕ) (hQ : 0 < Q)
    (k : Fin n) (w : ℚ) (hw : w ∈ nearbyRationalGrid v η Q k) :
    |w - v k| ≤ η := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  simpa [nearbyRationalGrid] using
    (abs_integer_grid_perturbation_le hQ (v k) η x hη hx)

/-- The family-wise scan finds a rational table within `η` of the
input, avoiding all listed nonzero polynomials. The test count is for
family-predicate calls, each of which scans at most `I.length` members. -/
theorem familyRationalGridScan_success
    {n : ℕ} {ι : Type*} [DecidableEq ι] (I : List ι)
    (P : ι → MvPolynomial (Fin n) ℚ)
    (hP : ∀ j ∈ I, P j ≠ 0)
    (v : Fin n → ℚ) (η : ℚ) (hη : 0 < η)
    (d : ℕ) (hdeg : ∀ j ∈ I, ∀ k, (P j).degreeOf k ≤ d) :
    ∃ w : Fin n → ℚ,
      (familyCoordinatewiseGridScan n I P
        (nearbyRationalGrid v η (d * I.length + 1))).2 = some w ∧
      (∀ k, |w k - v k| ≤ η) ∧
      (∀ j ∈ I, MvPolynomial.eval w (P j) ≠ 0) ∧
      (familyCoordinatewiseGridScan n I P
        (nearbyRationalGrid v η (d * I.length + 1))).1 ≤
        n * (d * I.length + 1) := by
  let Q : ℕ := d * I.length + 1
  have hQ : 0 < Q := by simp [Q]
  have hsize : ∀ k : Fin n,
      d * I.length < (nearbyRationalGrid v η Q k).card := by
    intro k
    rw [nearbyRationalGrid_card v η hη Q hQ k]
    exact Nat.lt_succ_self _
  obtain ⟨w, hwScan, hwGrid, hwNonzero⟩ :=
    familyCoordinatewiseGridScan_success n I P hP d hdeg
      (nearbyRationalGrid v η Q) hsize
  refine ⟨w, hwScan, ?_, hwNonzero, ?_⟩
  · intro k
    exact nearbyRationalGrid_abs_sub_le v η hη.le Q hQ k (w k) (hwGrid k)
  · have hcount := familyCoordinatewiseGridScan_tests_le_sum n I P
      (nearbyRationalGrid v η Q)
    simpa [Q, nearbyRationalGrid_card v η hη Q hQ,
      Finset.sum_const, Fintype.card_fin, Nat.mul_comm] using hcount

end FairDivision.FE
