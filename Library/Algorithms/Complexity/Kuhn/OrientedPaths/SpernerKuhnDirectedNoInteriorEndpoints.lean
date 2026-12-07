import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedDoorCoverage
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnOtherDoor
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedRainbow

/-!
# No directed endpoint in an interior nested cell

A nonrainbow cell with a door has two oppositely signed ordinary doors.
A rainbow cell below the top dimension has one ordinary door and one
oppositely routed vertical edge. Thus every such active cell has both an
incoming and an outgoing directed edge. The top-dimensional rainbow case
is reserved as the computational Sperner output.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- An active nonrainbow nested cell has both incoming and outgoing edges. -/
theorem KuhnNestedColoring.nonrainbow_has_in_out {n q : ℕ}
    (C : KuhnNestedColoring n q) (hq : 0 < q)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (hnot : ¬ isPanchromatic (C.color j).color c.simplexVerts)
    (hex : ∃ m : Fin (j.val + 2), C.isDoor ⟨j, (c, m)⟩) :
    (∃ s : KuhnRecursiveState n q,
      KuhnNestedEdge C s (some ⟨j, c⟩)) ∧
    (∃ t : KuhnRecursiveState n q,
      KuhnNestedEdge C (some ⟨j, c⟩) t) := by
  obtain ⟨mp, mn, hpos, hneg⟩ :=
    kuhnNonrainbow_has_both_door_signs (C.color j).color c hnot hex
  exact ⟨C.positive_door_has_predecessor hq j c mp hpos,
    C.negative_door_has_successor hq j c mn hneg⟩

/-- A rainbow nested cell below top dimension has both incoming and
outgoing edges, one ordinary and one vertical. -/
theorem KuhnNestedColoring.lower_rainbow_has_in_out {n q : ℕ}
    (C : KuhnNestedColoring n q) (hq : 0 < q)
    (j : Fin n) (hj : j.val + 1 < n)
    (c : Cell (j.val + 1) q)
    (hp : isPanchromatic (C.color j).color c.simplexVerts) :
    (∃ s : KuhnRecursiveState n q,
      KuhnNestedEdge C s (some ⟨j, c⟩)) ∧
    (∃ t : KuhnRecursiveState n q,
      KuhnNestedEdge C (some ⟨j, c⟩) t) := by
  obtain ⟨m, hd, _⟩ := C.rainbow_unique_door j c hp
  have hne : C.rawSignedPort ⟨j, (c, m)⟩ ≠ 0 :=
    (C.rawSignedPort_ne_zero_iff_door ⟨j, (c, m)⟩).mpr hd
  by_cases hpos : 0 < C.rawSignedPort ⟨j, (c, m)⟩
  · refine ⟨C.positive_door_has_predecessor hq j c m hpos, ?_⟩
    exact ⟨some ⟨⟨j.val + 1, hj⟩, kuhnFaceLiftCell c⟩,
      KuhnNestedEdge.upward j hj c m hp hpos⟩
  · have hneg : C.rawSignedPort ⟨j, (c, m)⟩ < 0 := by omega
    refine ⟨?_, C.negative_door_has_successor hq j c m hneg⟩
    exact ⟨some ⟨⟨j.val + 1, hj⟩, kuhnFaceLiftCell c⟩,
      KuhnNestedEdge.downward j hj c m hp hneg⟩

end FairDivision.FE
