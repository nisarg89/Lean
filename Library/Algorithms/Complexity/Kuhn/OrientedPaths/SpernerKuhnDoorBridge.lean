import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerDoorEndpoints

/-!
# Colored-door counts on the concrete Kuhn grid

The finite Kuhn cell's indexed facets coincide with the one-vertex deletions
used by the abstract CC0 Sperner parity theorem. This identifies its local
door count with the abstract count without assuming an orientation or an
algorithmic label oracle.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open SpernerND

/-- The indexed facet is the top-cell vertex set with the indexed vertex
erased. -/
theorem kuhnFacetVerts_eq_erase {d q : ℕ}
    (c : Cell d q) (m : Fin (d + 1)) :
    facetVerts c m = c.simplexVerts.erase (c.vertex m) := by
  exact Finset.image_erase c.vertex_injective Finset.univ m

/-- Count the doors of a concrete Kuhn cell by the indices of the omitted
vertices. -/
def kuhnDoorCount {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) : ℕ :=
  (Finset.univ.filter fun m : Fin (d + 1) =>
    isDoor color (facetVerts c m)).card

/-- Indexed Kuhn doors and abstract one-vertex-deletion doors have exactly
the same count. -/
theorem kuhnDoorCount_eq_abstract {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) :
    kuhnDoorCount color c = simplexDoorCount color c.simplexVerts := by
  rw [simplexDoorCount_eq_card_filter color c.simplexVerts_card]
  unfold kuhnDoorCount
  apply Finset.card_bij (fun m _ => c.vertex m)
  · intro m hm
    have hd : isDoor color (facetVerts c m) := (Finset.mem_filter.mp hm).2
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
    · simpa only [kuhnFacetVerts_eq_erase] using hd
  · intro m _ m' _ h
    exact c.vertex_injective h
  · intro v hv
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_image.mp hm with ⟨m, _, rfl⟩
    refine ⟨m, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simpa only [kuhnFacetVerts_eq_erase] using hd⟩

/-- A Kuhn top cell is fully labeled precisely when it has one indexed
door. -/
theorem kuhnPanchromatic_iff_one_door {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) :
    isPanchromatic color c.simplexVerts ↔ kuhnDoorCount color c = 1 := by
  rw [kuhnDoorCount_eq_abstract]
  exact panchromatic_iff_one_door color c.simplexVerts c.simplexVerts_card

/-- A Kuhn top cell has at most two indexed doors. -/
theorem kuhnDoorCount_le_two {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) :
    kuhnDoorCount color c ≤ 2 := by
  rw [kuhnDoorCount_eq_abstract]
  exact simplex_door_count_le_two color c.simplexVerts c.simplexVerts_card

end FairDivision.FE
