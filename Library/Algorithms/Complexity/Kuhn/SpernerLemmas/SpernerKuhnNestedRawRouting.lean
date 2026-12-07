import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedPort
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnVerticalRainbowDoor
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighborSigned

/-!
# Raw signs for recursive directed Sperner routing

At a same-dimensional crossing the ordinary door sign reverses. At a
vertical crossing, the upper zero-facet sign equals the lower rainbow
cell's unique ordinary-door sign. The lower cell treats the upward link as
the opposite *role* from its ordinary door, so these equalities produce
one entering and one leaving edge at every nonterminal cell.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- The raw determinant sign at a nested candidate door. -/
def KuhnNestedColoring.rawSignedPort {n q : ℕ}
    (C : KuhnNestedColoring n q) (p : KuhnNestedPort n q) : ℤ :=
  kuhnSignedFacet (C.color p.1).color p.2.1 p.2.2

/-- Raw signed incidence is nonzero exactly on genuine doors. -/
theorem KuhnNestedColoring.rawSignedPort_ne_zero_iff_door {n q : ℕ}
    (C : KuhnNestedColoring n q) (p : KuhnNestedPort n q) :
    C.rawSignedPort p ≠ 0 ↔ C.isDoor p := by
  change kuhnSignedFacet (C.color p.1).color p.2.1 p.2.2 ≠ 0 ↔
    SpernerND.isDoor (C.color p.1).color (facetVerts p.2.1 p.2.2)
  exact kuhnSignedFacet_ne_zero_iff_door
    (C.color p.1).color p.2.1 p.2.2

/-- The ordinary door of a rainbow lower cell and the zero facet of its
higher lift carry equal raw signs. -/
theorem KuhnNestedColoring.vertical_rawSignedPort_equal {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (hj : j.val + 1 < n)
    (c : Cell (j.val + 1) q)
    (hp : isPanchromatic (C.color j).color c.simplexVerts) :
    ∃ m : Fin (j.val + 2),
      C.isDoor ⟨j, (c, m)⟩ ∧
      C.rawSignedPort ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, 0)⟩ =
        C.rawSignedPort ⟨j, (c, m)⟩ := by
  let upper : SpernerColoring (j.val + 2) q :=
    C.color ⟨j.val + 1, hj⟩
  have hcol : (kuhnFaceColor upper).color = (C.color j).color := by
    funext p
    exact C.compatible j hj p
  have hpc : isPanchromatic (kuhnFaceColor upper).color c.simplexVerts := by
    simpa only [hcol] using hp
  obtain ⟨m, hm, hs⟩ := kuhnRainbow_vertical_door upper c hpc
  refine ⟨m, ?_, ?_⟩
  · change SpernerND.isDoor (C.color j).color (facetVerts c m)
    simpa only [hcol] using hm
  · change kuhnSignedFacet upper.color (kuhnFaceLiftCell c) 0 =
      kuhnSignedFacet (C.color j).color c m
    simpa only [hcol] using hs

/-- Same-dimensional lateral crossings reverse the raw sign. -/
theorem KuhnNestedColoring.lateral_rawSignedPort_opposite {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c c' : Cell (j.val + 1) q)
    (m : Fin (j.val + 2))
    (h : kuhnFacetNeighbor? c m = some c') :
    ∃ m' : Fin (j.val + 2),
      facetVerts c m = facetVerts c' m' ∧
      C.rawSignedPort ⟨j, (c', m')⟩ =
        -C.rawSignedPort ⟨j, (c, m)⟩ := by
  obtain ⟨m', hf, hs⟩ :=
    kuhnFacetNeighbor?_signed_reverse (C.color j).color c c' m h
  exact ⟨m', hf, hs⟩

end FairDivision.FE
