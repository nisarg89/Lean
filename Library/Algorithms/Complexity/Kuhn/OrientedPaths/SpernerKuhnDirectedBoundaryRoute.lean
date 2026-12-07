import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedEdgeSigns
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedBoundary

/-!
# Route every higher nested boundary door through a lower rainbow cell

The compiled boundary classification and vertical raw-sign equality turn a
failed lateral move into the corresponding directed vertical edge. This
handles both incoming positive and outgoing negative ordinary doors above
dimension one.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A negative upper boundary door leaves its cell for the unique lower
rainbow cell. -/
theorem KuhnNestedColoring.negative_boundary_edge {n q d : ℕ}
    (C : KuhnNestedColoring n q) (hd : d + 1 < n)
    (c : Cell (d + 2) q) (m : Fin (d + 3))
    (hneg : C.rawSignedPort ⟨⟨d + 1, hd⟩, (c, m)⟩ < 0)
    (hnone : kuhnFacetNeighbor? c m = none) :
    ∃ lower : Cell (d + 1) q,
      KuhnNestedEdge C (some ⟨⟨d + 1, hd⟩, c⟩)
        (some ⟨⟨d, by omega⟩, lower⟩) := by
  let upper : SpernerColoring (d + 2) q := C.color ⟨d + 1, hd⟩
  have hdoor : C.isDoor ⟨⟨d + 1, hd⟩, (c, m)⟩ :=
    (C.rawSignedPort_ne_zero_iff_door _).mp (by omega)
  have hm : m = 0 :=
    (kuhnDoor_no_neighbor_zero_facet upper c m hdoor hnone).1
  obtain ⟨lower, ⟨hlift, hp⟩, _⟩ :=
    C.boundaryDoor_descends_unique hd c m hdoor hnone
  let j0 : Fin n := ⟨d, by omega⟩
  have hstep : j0.val + 1 < n := by simpa [j0] using hd
  obtain ⟨k, _, heq⟩ := C.vertical_rawSignedPort_equal j0 hstep lower hp
  have hnegLower : C.rawSignedPort ⟨j0, (lower, k)⟩ < 0 := by
    rw [hlift, hm] at hneg
    rw [← heq]
    exact hneg
  refine ⟨lower, ?_⟩
  rw [hlift]
  exact KuhnNestedEdge.downward j0 hstep lower k hp hnegLower

/-- A positive upper boundary door is entered from the unique lower
rainbow cell. -/
theorem KuhnNestedColoring.positive_boundary_edge {n q d : ℕ}
    (C : KuhnNestedColoring n q) (hd : d + 1 < n)
    (c : Cell (d + 2) q) (m : Fin (d + 3))
    (hpos : 0 < C.rawSignedPort ⟨⟨d + 1, hd⟩, (c, m)⟩)
    (hnone : kuhnFacetNeighbor? c m = none) :
    ∃ lower : Cell (d + 1) q,
      KuhnNestedEdge C (some ⟨⟨d, by omega⟩, lower⟩)
        (some ⟨⟨d + 1, hd⟩, c⟩) := by
  let upper : SpernerColoring (d + 2) q := C.color ⟨d + 1, hd⟩
  have hdoor : C.isDoor ⟨⟨d + 1, hd⟩, (c, m)⟩ :=
    (C.rawSignedPort_ne_zero_iff_door _).mp (by omega)
  have hm : m = 0 :=
    (kuhnDoor_no_neighbor_zero_facet upper c m hdoor hnone).1
  obtain ⟨lower, ⟨hlift, hp⟩, _⟩ :=
    C.boundaryDoor_descends_unique hd c m hdoor hnone
  let j0 : Fin n := ⟨d, by omega⟩
  have hstep : j0.val + 1 < n := by simpa [j0] using hd
  obtain ⟨k, _, heq⟩ := C.vertical_rawSignedPort_equal j0 hstep lower hp
  have hposLower : 0 < C.rawSignedPort ⟨j0, (lower, k)⟩ := by
    rw [hlift, hm] at hpos
    rw [← heq]
    exact hpos
  refine ⟨lower, ?_⟩
  rw [hlift]
  exact KuhnNestedEdge.upward j0 hstep lower k hp hposLower

end FairDivision.FE
