import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnSignedFacet

/-!
# Signed orientation of the unified Kuhn-facet neighbor

Every successful finite neighbor move reverses the signed low-color facet
value at the common facet. This combines the middle permutation swap, the
zero-to-last base shift, and its inverse. The theorem does not select a door
or establish the global boundary routing needed for End-of-Line.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The neighbor returned by the finite facet operation presents the same
facet with the opposite signed low-color value. -/
theorem kuhnFacetNeighbor?_signed_reverse {d q : ℕ}
    (color : Pt (d + 1) q → Fin (d + 2))
    (c c' : Cell (d + 1) q) (m : Fin (d + 2))
    (h : kuhnFacetNeighbor? c m = some c') :
    ∃ m' : Fin (d + 2),
      facetVerts c m = facetVerts c' m' ∧
      kuhnSignedFacet color c' m' = -kuhnSignedFacet color c m := by
  unfold kuhnFacetNeighbor? at h
  split_ifs at h with hzero hlast
  · unfold kuhnZeroFacetNeighbor? at h
    split_ifs at h with hv
    · have heq : shiftCell c hv = c' := Option.some.inj h
      subst c'
      refine ⟨Fin.last (d + 1), ?_, ?_⟩
      · simpa [hzero] using (shiftCell_facet c hv).symm
      · simpa [hzero] using kuhnSignedFacet_shift color c hv
  · unfold kuhnLastFacetNeighbor? at h
    split_ifs at h with hv
    · have heq : predCell c hv = c' := Option.some.inj h
      subst c'
      refine ⟨0, ?_, ?_⟩
      · have hf := shiftCell_facet (predCell c hv) (shiftValid_predCell c hv)
        rw [shiftCell_predCell] at hf
        simpa [hlast] using hf
      · have hs := kuhnSignedFacet_pred color c hv
        rw [hlast]
        omega
  · unfold kuhnMiddleFacetNeighbor? at h
    split_ifs at h with hm0 hmn hv
    · have heq : flipCell c m hm0 hmn hv = c' := Option.some.inj h
      subst c'
      refine ⟨m, ?_, ?_⟩
      · exact (flipCell_facet c m hm0 hmn hv).symm
      · exact kuhnSignedFacet_flip color c m hm0 hmn hv

end FairDivision.FE
