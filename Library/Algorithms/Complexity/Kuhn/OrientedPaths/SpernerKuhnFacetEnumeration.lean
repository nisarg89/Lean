import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnDetNonzeroDoor

/-!
# Ordered enumeration of a Kuhn facet

Removing vertex `m` from a top cell is the same finite set as enumerating
the remaining vertices in order with `m.succAbove`. This gives the bridge
between the ordered color determinant and the unordered Sperner door.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A Kuhn facet is precisely the image of its ordered retained vertices. -/
theorem kuhnFacetVerts_eq_image_succAbove {d q : ℕ}
    (c : Cell d q) (m : Fin (d + 1)) :
    facetVerts c m =
      Finset.univ.image (fun col : Fin d => c.vertex (m.succAbove col)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hjne : j ≠ m := (Finset.mem_erase.mp hj).1
    obtain ⟨col, hcol⟩ := Fin.exists_succAbove_eq hjne
    exact Finset.mem_image.mpr ⟨col, Finset.mem_univ _, by rw [hcol]⟩
  · intro hv
    obtain ⟨col, _, rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_image.mpr
    exact ⟨m.succAbove col,
      Finset.mem_erase.mpr ⟨Fin.succAbove_ne m col, Finset.mem_univ _⟩,
      rfl⟩

end FairDivision.FE
