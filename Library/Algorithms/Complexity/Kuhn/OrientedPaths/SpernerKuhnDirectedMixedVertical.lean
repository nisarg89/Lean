import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedRainbowSign
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedEdgeSigns

/-!
# No opposite vertical roles at one rainbow lifted cell

If the lower rainbow cell's door is negative, the lift's zero facet is
negative. The lift cannot itself be rainbow with a positive ordinary door.
The positive/negative version is symmetric. These exclude mixed upward and
downward edge cases in the graph-degree proof.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- A lower negative vertical door excludes a positive ordinary door when
the higher lift is itself rainbow. -/
theorem KuhnNestedColoring.negative_lift_excludes_upper_positive {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (hj : j.val + 1 < n)
    (c : Cell (j.val + 1) q) (m : Fin (j.val + 2))
    (hp : isPanchromatic (C.color j).color c.simplexVerts)
    (hneg : C.rawSignedPort ⟨j, (c, m)⟩ < 0)
    (hpUpper : isPanchromatic
      (C.color ⟨j.val + 1, hj⟩).color
      (kuhnFaceLiftCell c).simplexVerts)
    (k : Fin ((j.val + 1) + 2))
    (hposUpper : 0 < C.rawSignedPort
      ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, k)⟩) : False := by
  have hnegUpper := C.downward_edge_source_negative j hj c m hp hneg
  exact C.rainbow_no_opposite_raw_signs
    ⟨j.val + 1, hj⟩ (kuhnFaceLiftCell c) hpUpper k 0 hposUpper hnegUpper

/-- A lower positive vertical door excludes a negative ordinary door when
the higher lift is itself rainbow. -/
theorem KuhnNestedColoring.positive_lift_excludes_upper_negative {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (hj : j.val + 1 < n)
    (c : Cell (j.val + 1) q) (m : Fin (j.val + 2))
    (hp : isPanchromatic (C.color j).color c.simplexVerts)
    (hpos : 0 < C.rawSignedPort ⟨j, (c, m)⟩)
    (hpUpper : isPanchromatic
      (C.color ⟨j.val + 1, hj⟩).color
      (kuhnFaceLiftCell c).simplexVerts)
    (k : Fin ((j.val + 1) + 2))
    (hnegUpper : C.rawSignedPort
      ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, k)⟩ < 0) : False := by
  have hposUpper := C.upward_edge_target_positive j hj c m hp hpos
  exact C.rainbow_no_opposite_raw_signs
    ⟨j.val + 1, hj⟩ (kuhnFaceLiftCell c) hpUpper 0 k hposUpper hnegUpper

end FairDivision.FE
