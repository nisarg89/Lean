import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor

/-!
# Reversibility of a Kuhn facet move

The finite neighbor operation crosses a shared facet. Its reverse is the
neighbor operation at the facet index seen from the other cell. This is a
local geometric input for a directed Sperner door graph; it does not yet
choose or orient the graph's doors.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every successful facet move has an explicit reverse facet index. -/
theorem kuhnFacetNeighbor?_reverse {d q : ℕ}
    (c c' : Cell (d + 1) q) (m : Fin (d + 2))
    (h : kuhnFacetNeighbor? c m = some c') :
    ∃ m' : Fin (d + 2), kuhnFacetNeighbor? c' m' = some c := by
  obtain ⟨hne, m', hfacet⟩ := kuhnFacetNeighbor?_sound c c' m h
  exact ⟨m', kuhnFacetNeighbor?_complete c' c m' m hfacet.symm hne.symm⟩

end FairDivision.FE
