import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedBoundaryRoute
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnOneSourceSign

/-!
# The sole bottom-boundary route is the prescribed external source

The one-dimensional boundary classification and +1 signed source door
rule out a negative bottom-boundary departure. Every positive bottom door
is entered from the external source state.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every one-dimensional boundary door has raw signed value +1. -/
theorem KuhnNestedColoring.bottom_boundary_sign_one {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q)
    (c : Cell 1 q) (m : Fin 2)
    (hdoor : C.isDoor ⟨⟨0, hn⟩, (c, m)⟩)
    (hnone : kuhnFacetNeighbor? c m = none) :
    C.rawSignedPort ⟨⟨0, hn⟩, (c, m)⟩ = 1 := by
  obtain ⟨hc, hm⟩ :=
    kuhnOneBoundaryDoor_eq_source q hq (C.color ⟨0, hn⟩)
      c m hdoor hnone
  subst c
  subst m
  exact kuhnOneSource_zero_signed q hq (C.color ⟨0, hn⟩)

/-- A negative one-dimensional door always has a lateral neighbor. -/
theorem KuhnNestedColoring.negative_bottom_has_neighbor {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q)
    (c : Cell 1 q) (m : Fin 2)
    (hneg : C.rawSignedPort ⟨⟨0, hn⟩, (c, m)⟩ < 0) :
    (kuhnFacetNeighbor? c m).isSome := by
  by_contra hnot
  have hnone : kuhnFacetNeighbor? c m = none := by
    cases h : kuhnFacetNeighbor? c m with
    | none => rfl
    | some c' => simp [h] at hnot
  have hdoor := (C.rawSignedPort_ne_zero_iff_door ⟨⟨0, hn⟩, (c, m)⟩).mp (by omega)
  have hsign := C.bottom_boundary_sign_one hn hq c m hdoor hnone
  omega

/-- A positive one-dimensional boundary door is entered from the unique
external source. -/
theorem KuhnNestedColoring.positive_bottom_from_source {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q)
    (c : Cell 1 q) (m : Fin 2)
    (hpos : 0 < C.rawSignedPort ⟨⟨0, hn⟩, (c, m)⟩)
    (hnone : kuhnFacetNeighbor? c m = none) :
    KuhnNestedEdge C none (some ⟨⟨0, hn⟩, c⟩) := by
  have hdoor := (C.rawSignedPort_ne_zero_iff_door ⟨⟨0, hn⟩, (c, m)⟩).mp (by omega)
  obtain ⟨hc, _⟩ :=
    kuhnOneBoundaryDoor_eq_source q hq (C.color ⟨0, hn⟩)
      c m hdoor hnone
  subst c
  exact KuhnNestedEdge.source hn hq

end FairDivision.FE
