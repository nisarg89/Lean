import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetEnumeration
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.GroupTheory.Perm.Fin

/-!
# A Sperner door has a permutation color matrix

A door uses each low color once. Its ordered low-color indicator matrix is
therefore a permutation matrix, whose determinant is a unit. This is the
converse to `kuhnFacetColorDet_ne_zero_implies_door`.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open SpernerND

/-- A door's indexed colors are exactly the low-color set. -/
theorem kuhnDoor_indexed_colors {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hdoor : isDoor color (facetVerts c m)) :
    Finset.univ.image (fun col : Fin d => color (c.vertex (m.succAbove col))) =
      (Finset.univ : Finset (Fin (d + 1))).erase (Fin.last d) := by
  simpa only [kuhnFacetVerts_eq_image_succAbove, Finset.image_image,
    Function.comp_def] using hdoor.2

/-- Every indexed vertex of a door avoids the top color. -/
theorem kuhnDoor_no_top {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hdoor : isDoor color (facetVerts c m))
    (col : Fin d) :
    color (c.vertex (m.succAbove col)) ≠ Fin.last d := by
  have hm : color (c.vertex (m.succAbove col)) ∈
      (Finset.univ : Finset (Fin (d + 1))).erase (Fin.last d) := by
    rw [← kuhnDoor_indexed_colors color c m hdoor]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ col)
  exact (Finset.mem_erase.mp hm).1

/-- Every low color is attained at some indexed door vertex. -/
theorem kuhnDoor_covers_low {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hdoor : isDoor color (facetVerts c m))
    (row : Fin d) :
    ∃ col : Fin d, color (c.vertex (m.succAbove col)) = row.castSucc := by
  have hm : row.castSucc ∈
      (Finset.univ : Finset (Fin (d + 1))).erase (Fin.last d) :=
    Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last row, Finset.mem_univ _⟩
  rw [← kuhnDoor_indexed_colors color c m hdoor] at hm
  obtain ⟨col, _, hcol⟩ := Finset.mem_image.mp hm
  exact ⟨col, hcol⟩

/-- The indexed low colors of a door form a permutation, and the door
matrix determinant is exactly its sign. This sign can be evaluated through
Mathlib's inversion-pair formula on `Fin d`. -/
theorem kuhnDoor_det_eq_sign {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hdoor : isDoor color (facetVerts c m)) :
    ∃ σ : Equiv.Perm (Fin d),
      (∀ col : Fin d, σ col =
        (color (c.vertex (m.succAbove col))).castPred
          (kuhnDoor_no_top color c m hdoor col)) ∧
      kuhnFacetColorDet color c m = (σ.sign : ℤ) := by
  let low : Fin d → Fin d := fun col =>
    (color (c.vertex (m.succAbove col))).castPred
      (kuhnDoor_no_top color c m hdoor col)
  have hsurj : Function.Surjective low := by
    intro row
    obtain ⟨col, hcol⟩ := kuhnDoor_covers_low color c m hdoor row
    refine ⟨col, ?_⟩
    apply Fin.castSucc_injective
    simpa [low, Fin.castSucc_castPred] using hcol
  let σ : Equiv.Perm (Fin d) :=
    Equiv.ofBijective low (Finite.surjective_iff_bijective.mp hsurj)
  have hmat : kuhnFacetColorMatrix color c m = (σ⁻¹).permMatrix ℤ := by
    ext row col
    have hiff : color (c.vertex (m.succAbove col)) = row.castSucc ↔
        col = σ.symm row := by
      have hlow : color (c.vertex (m.succAbove col)) = row.castSucc ↔
          low col = row := by
        constructor
        · intro hc
          apply Fin.castSucc_injective
          simpa [low, Fin.castSucc_castPred] using hc
        · intro hl
          have h := congrArg Fin.castSucc hl
          simpa [low, Fin.castSucc_castPred] using h
      rw [hlow]
      have hs : σ col = low col := rfl
      rw [← hs]
      exact σ.apply_eq_iff_eq_symm_apply
    simp [kuhnFacetColorMatrix, Equiv.Perm.permMatrix, hiff, eq_comm]
  refine ⟨σ, ?_, ?_⟩
  · intro col
    rfl
  · rw [kuhnFacetColorDet, hmat, Matrix.det_permutation, Equiv.Perm.sign_inv]
    norm_cast

/-- The exact door sign is a product of one comparison for every
ordered pair of low-color positions. This is the mathematical identity
underlying the quadratic-size inversion-parity computation. -/
theorem kuhnDoor_det_eq_inversion_product {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hdoor : isDoor color (facetVerts c m)) :
    ∃ σ : Equiv.Perm (Fin d),
      (∀ col : Fin d, σ col =
        (color (c.vertex (m.succAbove col))).castPred
          (kuhnDoor_no_top color c m hdoor col)) ∧
      kuhnFacetColorDet color c m =
        ((∏ j : Fin d, ∏ i ∈ Finset.Iio j,
          if σ i < σ j then (1 : ℤˣ) else -1) : ℤ) := by
  obtain ⟨σ, hlow, hdet⟩ := kuhnDoor_det_eq_sign color c m hdoor
  refine ⟨σ, hlow, ?_⟩
  rw [hdet, σ.sign_eq_prod_prod_Iio]
  simp only [Units.coe_prod, apply_ite, Units.val_one, Units.coe_neg_one]

/-- The door determinant is nonzero, as a corollary of its exact sign. -/
theorem kuhnDoor_det_ne_zero {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hdoor : isDoor color (facetVerts c m)) :
    kuhnFacetColorDet color c m ≠ 0 := by
  obtain ⟨σ, _, hsign⟩ := kuhnDoor_det_eq_sign color c m hdoor
  rw [hsign]
  exact σ.sign.isUnit.ne_zero

end FairDivision.FE
