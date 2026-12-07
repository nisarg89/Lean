import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryMiddle

/-!
# Which finite Kuhn door can leave the simplex?

At a properly colored Sperner door, the finite neighbor operation can fail
only at the zero facet. Such a facet lies on the face opposite the top
color. This is the local boundary classification used by the recursive
boundary-routing construction; it is not itself the global EOL source proof.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

theorem kuhnDoor_no_neighbor_zero_facet {d q : ℕ}
    (C : SpernerColoring (d + 1) q)
    (c : Cell (d + 1) q) (m : Fin (d + 2))
    (hdoor : SpernerND.isDoor C.color (facetVerts c m))
    (hnone : kuhnFacetNeighbor? c m = none) :
    m = 0 ∧
      ∀ v ∈ facetVerts c m, v.1 (Fin.last (d + 1)) = 0 := by
  by_cases hzero : m = 0
  · subst m
    constructor
    · rfl
    · have hnoneZ : kuhnZeroFacetNeighbor? c = none := by
        simpa [kuhnFacetNeighbor?] using hnone
      have hshift : ¬ ShiftValid c := by
        intro hv
        simp [kuhnZeroFacetNeighbor?, hv] at hnoneZ
      exact kuhnZeroFacet_zero_of_not_shift_valid c hshift
  by_cases hlast : m = Fin.last (d + 1)
  · subst m
    have hnoneL : kuhnLastFacetNeighbor? c = none := by
      simpa [kuhnFacetNeighbor?, hzero] using hnone
    have hdown : ¬ DownValid c := by
      intro hv
      simp [kuhnLastFacetNeighbor?, hv] at hnoneL
    exact (kuhnLastFacet_not_door_of_not_down_valid C c hdown hdoor).elim
  have hm0 : 0 < m.val := by
    have hne : m.val ≠ 0 := by
      intro heq
      exact hzero (Fin.ext heq)
    omega
  have hmn : m.val < d + 1 := by
    have hne : m.val ≠ d + 1 := by
      intro heq
      exact hlast (Fin.ext (by simpa using heq))
    have := m.isLt
    omega
  have hnoneM : kuhnMiddleFacetNeighbor? c m = none := by
    simpa [kuhnFacetNeighbor?, hzero, hlast] using hnone
  exact (kuhnMiddleFacet_not_door_of_no_neighbor C c m hm0 hmn hnoneM hdoor).elim

end FairDivision.FE
