import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnColorCofactor

/-!
# Duplicate colors force the augmented determinant to vanish

Two identically colored vertices give equal columns in the augmented
color matrix. This is the determinant-zero half of the within-cell
signed-door cancellation proof.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Equal colors give equal columns in the augmented color matrix. -/
theorem kuhnAugmentedColorMatrix_column_eq {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (a b : Fin (d + 1))
    (hcolor : color (c.vertex a) = color (c.vertex b))
    (row : Fin (d + 1)) :
    kuhnAugmentedColorMatrix color c row a =
      kuhnAugmentedColorMatrix color c row b := by
  by_cases hlast : row = Fin.last d
  · simp [kuhnAugmentedColorMatrix, hlast]
  · simp [kuhnAugmentedColorMatrix, hlast, hcolor]

/-- A top cell that is not fully labeled has two differently indexed
vertices of the same color. -/
theorem kuhnColor_duplicate_of_not_panchromatic {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (hnot : ¬ SpernerND.isPanchromatic color c.simplexVerts) :
    ∃ a b : Fin (d + 1), a ≠ b ∧
      color (c.vertex a) = color (c.vertex b) := by
  by_contra hnone
  push Not at hnone
  have hinj : Function.Injective (fun i : Fin (d + 1) => color (c.vertex i)) := by
    intro a b hcolor
    by_contra hab
    exact hnone a b hab hcolor
  have hsurj := Finite.surjective_of_injective hinj
  have himage : c.simplexVerts.image color =
      (Finset.univ : Finset (Fin (d + 1))) := by
    ext k
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      obtain ⟨i, hi⟩ := hsurj k
      apply Finset.mem_image.mpr
      refine ⟨c.vertex i, ?_, hi⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  exact hnot ⟨c.simplexVerts_card, himage⟩

/-- Duplicate colors make the augmented color determinant zero. -/
theorem kuhnAugmentedColorMatrix_det_zero_of_duplicate {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (a b : Fin (d + 1)) (hab : a ≠ b)
    (hcolor : color (c.vertex a) = color (c.vertex b)) :
    (kuhnAugmentedColorMatrix color c).det = 0 := by
  apply Matrix.det_zero_of_column_eq hab
  intro row
  exact kuhnAugmentedColorMatrix_column_eq color c a b hcolor row

/-- The augmented color determinant vanishes in every nonrainbow cell. -/
theorem kuhnAugmentedColorMatrix_det_zero_of_not_panchromatic {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (hnot : ¬ SpernerND.isPanchromatic color c.simplexVerts) :
    (kuhnAugmentedColorMatrix color c).det = 0 := by
  obtain ⟨a, b, hab, hcolor⟩ :=
    kuhnColor_duplicate_of_not_panchromatic color c hnot
  exact kuhnAugmentedColorMatrix_det_zero_of_duplicate color c a b hab hcolor

end FairDivision.FE
