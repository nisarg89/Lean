import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedEdgeSigns
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnOneSourceDoor

/-!
# Directed graph activity implies an ordinary door

Every incident edge, including a vertical edge and the prescribed external
source edge, is attached to a genuine low-color facet of its cell. This
excludes isolated zero-door cells from endpoint decoding.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A cell with an outgoing edge has an ordinary door. -/
theorem KuhnNestedColoring.outgoing_edge_has_door {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (t : KuhnRecursiveState n q)
    (h : KuhnNestedEdge C (some ⟨j, c⟩) t) :
    ∃ m : Fin (j.val + 2), C.isDoor ⟨j, (c, m)⟩ := by
  cases h with
  | lateral j c c' m hneg hn =>
      exact ⟨m, (C.rawSignedPort_ne_zero_iff_door ⟨j, (c, m)⟩).mp (by omega)⟩
  | upward j hj c m hp hpos =>
      exact ⟨m, (C.rawSignedPort_ne_zero_iff_door ⟨j, (c, m)⟩).mp (by omega)⟩
  | downward j hj c m hp hneg =>
      have hs := C.downward_edge_source_negative j hj c m hp hneg
      exact ⟨0, (C.rawSignedPort_ne_zero_iff_door ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, 0)⟩).mp (by omega)⟩

/-- A cell with an incoming edge has an ordinary door. -/
theorem KuhnNestedColoring.incoming_edge_has_door {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (s : KuhnRecursiveState n q)
    (h : KuhnNestedEdge C s (some ⟨j, c⟩)) :
    ∃ m : Fin (j.val + 2), C.isDoor ⟨j, (c, m)⟩ := by
  cases h with
  | lateral j c₀ _ m hneg hn =>
      obtain ⟨m', _, hpos⟩ := C.lateral_edge_target_positive j c₀ c m hneg hn
      exact ⟨m', (C.rawSignedPort_ne_zero_iff_door ⟨j, (c, m')⟩).mp (by omega)⟩
  | upward j hj c m hp hpos =>
      have hs := C.upward_edge_target_positive j hj c m hp hpos
      exact ⟨0, (C.rawSignedPort_ne_zero_iff_door ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, 0)⟩).mp (by omega)⟩
  | downward j hj c m hp hneg =>
      exact ⟨m, (C.rawSignedPort_ne_zero_iff_door ⟨j, (c, m)⟩).mp (by omega)⟩
  | source hn hq =>
      exact ⟨0, kuhnOneSource_zero_door q hq (C.color ⟨0, hn⟩)⟩

end FairDivision.FE
