import ArithmeticPrograms.Rational.CoordinateGridAvoidance

/-!
# Nearby rational perturbation preserving finitely many nonzero polynomials

The candidate set in each valuation coordinate is the affine image of the
integer grid `1,…,Q`. Coordinatewise grid avoidance works directly on
these rational candidate sets. This packages the exact mathematical
perturbation; coefficient representation and bit costs are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A rational point within `η` of an input vector preserves a finite
family of nonzero polynomials, when each polynomial has degree at most `d`
in every coordinate. The grid length is `Q = d * |I| + 1`. -/
theorem exists_nearby_rational_polynomial_perturbation
    {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → MvPolynomial (Fin n) ℚ)
    (hP : ∀ j ∈ I, P j ≠ 0)
    (v : Fin n → ℚ) (η : ℚ) (hη : 0 < η)
    (d : ℕ)
    (hdeg : ∀ j ∈ I, ∀ k, (P j).degreeOf k ≤ d) :
    ∃ w : Fin n → ℚ,
      (∀ k, |w k - v k| ≤ η) ∧
      ∀ j ∈ I, MvPolynomial.eval w (P j) ≠ 0 := by
  classical
  let Q : ℕ := d * I.card + 1
  have hQ : 0 < Q := by simp [Q]
  have hQrat : (0 : ℚ) < Q := by exact_mod_cast hQ
  let S : Fin n → Finset ℚ := fun k =>
    (positiveIntegerGrid Q).image (fun x => v k + η * x / Q)
  have hS : ∀ k, (S k).card = Q := by
    intro k
    have hinj : Function.Injective (fun x : ℚ => v k + η * x / Q) := by
      intro x y h
      have hdiv : η * x / Q = η * y / Q := add_left_cancel h
      have hmul : η * x = η * y :=
        (div_left_inj' (ne_of_gt hQrat)).mp hdiv
      exact mul_left_cancel₀ (ne_of_gt hη) hmul
    change ((positiveIntegerGrid Q).image
      (fun x : ℚ => v k + η * x / Q)).card = Q
    rw [Finset.card_image_of_injective _ hinj, card_positiveIntegerGrid]
  have hsize : ∀ k, d * I.card < (S k).card := by
    intro k
    rw [hS k]
    exact Nat.lt_succ_self _
  obtain ⟨w, hw, hnonzero⟩ :=
    exists_simultaneous_nonzero_eval_coordinate_grid
      I P hP d hdeg S hsize
  refine ⟨w, ?_, hnonzero⟩
  intro k
  obtain ⟨x, hx, hval⟩ := Finset.mem_image.mp (hw k)
  have hbound := abs_integer_grid_perturbation_le hQ (v k) η x hη.le hx
  rw [← hval]
  exact hbound

end FairDivision.FE
