import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnOneSourceSign
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor

/-! Uniqueness of the one-dimensional external source door. -/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The source cell's zero facet has no second one-dimensional Kuhn cell. -/
theorem kuhnOneSource_zero_no_neighbor (q : ℕ) (hq : 0 < q) :
    kuhnFacetNeighbor? (kuhnOneSourceCell q hq) 0 = none := by
  have hnot : ¬ ShiftValid (kuhnOneSourceCell q hq) := by
    intro hv
    have h := hv (Fin.last 1)
    have hidx : (Fin.last 1 : Fin 2) = 1 := by decide
    have hz : ((kuhnOneSourceCell q hq).vertex 1).1 1 = 0 := by
      rw [← hidx, kuhnOneSourceCell_vertex_last]
      simp [corner_val]
    simp [hidx, hz] at h
  simp [kuhnFacetNeighbor?, kuhnZeroFacetNeighbor?, hnot]

/-- Any one-dimensional top cell containing the source's corner facet
is the source cell itself. -/
theorem kuhnOneSource_unique_incident (q : ℕ) (hq : 0 < q)
    (c' : Cell 1 q) (m' : Fin 2)
    (hfacet : facetVerts (kuhnOneSourceCell q hq) 0 = facetVerts c' m') :
    c' = kuhnOneSourceCell q hq := by
  by_contra hne
  have h := kuhnFacetNeighbor?_complete
    (kuhnOneSourceCell q hq) c' 0 m' hfacet hne
  rw [kuhnOneSource_zero_no_neighbor] at h
  simp at h

end FairDivision.FE
