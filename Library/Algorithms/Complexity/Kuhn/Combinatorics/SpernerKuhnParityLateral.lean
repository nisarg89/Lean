import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnVerticalParity
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighborSigned

/-!
# Dimension-parity signs also reverse across lateral facets

The parity factor is constant within a dimension, so the existing signed
neighbor reversal remains valid after parity adjustment. Along with the
vertical theorem, both kinds of local edge have opposite incidences.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every successful lateral neighbor presents the shared facet with the
opposite dimension-parity signed value. -/
theorem kuhnParitySignedFacet_neighbor_reverse {d q : ℕ}
    (color : Pt (d + 1) q → Fin (d + 2))
    (c c' : Cell (d + 1) q) (m : Fin (d + 2))
    (h : kuhnFacetNeighbor? c m = some c') :
    ∃ m' : Fin (d + 2),
      facetVerts c m = facetVerts c' m' ∧
      kuhnParitySignedFacet color c' m' =
        -kuhnParitySignedFacet color c m := by
  obtain ⟨m', hf, hs⟩ := kuhnFacetNeighbor?_signed_reverse color c c' m h
  refine ⟨m', hf, ?_⟩
  simp only [kuhnParitySignedFacet, hs]
  ring

end FairDivision.FE
