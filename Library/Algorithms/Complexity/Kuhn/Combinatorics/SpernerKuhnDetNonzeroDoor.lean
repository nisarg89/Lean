import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetColorDet
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorBridge

/-!
# A nonzero facet determinant certifies a Sperner door

This is one direction of the determinant/door criterion needed for the
oriented Kuhn path. The converse, which identifies a door matrix with a
permutation matrix, is handled separately.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open SpernerND

/-- A nonzero low-color determinant prevents the top color from occurring
at any indexed facet vertex. -/
theorem kuhnFacetColorDet_ne_top {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1))
    (hdet : kuhnFacetColorDet color c m ≠ 0) (col : Fin d) :
    color (c.vertex (m.succAbove col)) ≠ Fin.last d := by
  intro htop
  apply hdet
  unfold kuhnFacetColorDet
  apply Matrix.det_eq_zero_of_column_eq_zero col
  intro row
  have hneq : Fin.last d ≠ row.castSucc := (Fin.castSucc_ne_last row).symm
  simp [kuhnFacetColorMatrix, htop, hneq]

/-- Every low color must occur in a facet with nonzero determinant. -/
theorem kuhnFacetColorDet_covers_low {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1))
    (hdet : kuhnFacetColorDet color c m ≠ 0) (row : Fin d) :
    ∃ col : Fin d, color (c.vertex (m.succAbove col)) = row.castSucc := by
  by_contra hnone
  push Not at hnone
  apply hdet
  unfold kuhnFacetColorDet
  apply Matrix.det_eq_zero_of_row_eq_zero row
  intro col
  simp [kuhnFacetColorMatrix, hnone col]

/-- A nonzero ordered low-color determinant implies the indexed facet is a door. -/
theorem kuhnFacetColorDet_ne_zero_implies_door {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1))
    (hdet : kuhnFacetColorDet color c m ≠ 0) :
    isDoor color (facetVerts c m) := by
  refine ⟨facetVerts_card c m, ?_⟩
  ext k
  constructor
  · intro hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hjne : j ≠ m := (Finset.mem_erase.mp hj).1
    obtain ⟨col, hcol⟩ := Fin.exists_succAbove_eq hjne
    have htop := kuhnFacetColorDet_ne_top color c m hdet col
    rw [hcol] at htop
    exact Finset.mem_erase.mpr ⟨htop, Finset.mem_univ _⟩
  · intro hk
    have hne : k ≠ Fin.last d := (Finset.mem_erase.mp hk).1
    obtain ⟨col, hcol⟩ :=
      kuhnFacetColorDet_covers_low color c m hdet (k.castPred hne)
    apply Finset.mem_image.mpr
    refine ⟨c.vertex (m.succAbove col), ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨m.succAbove col,
        Finset.mem_erase.mpr ⟨Fin.succAbove_ne m col, Finset.mem_univ _⟩, rfl⟩
    · simpa only [Fin.castSucc_castPred] using hcol

end FairDivision.FE
