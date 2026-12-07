import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnOutgoingLateral

/-!
# Completeness of the constructive vertical outgoing candidates

A positive ordinary door on a rainbow lower cell selects its upper lift.
A negative ordinary door selects the lower cell from that lift. These are
the two vertical cases in the directed graph's finite outgoing list.
The focused axiom audit compiles.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every upward edge from a positive rainbow lower cell is enumerated. -/
theorem KuhnNestedColoring.outgoingCandidates_upward {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (hj : j.val + 1 < n) (c : Cell (j.val + 1) q)
    (hp : SpernerND.isPanchromatic
      (C.color j).color c.simplexVerts)
    (m : Fin (j.val + 2))
    (hpos : 0 < C.rawSignedPort ⟨j, (c, m)⟩) :
    some ⟨⟨j.val + 1, hj⟩, kuhnFaceLiftCell c⟩ ∈
      C.outgoingCandidates (some ⟨j, c⟩) := by
  have hm : 0 < kuhnSignedFacet (C.color j).color c m := hpos
  have hchoose : kuhnPositiveDoorComparison? (C.color j).color c = some m := by
    rw [kuhnPositiveDoorComparison?_eq]
    exact kuhnPositiveDoor?_of_positive (C.color j).color c m hm
  simp [KuhnNestedColoring.outgoingCandidates,
    KuhnNestedColoring.outgoingUpwardCandidate?, hj, hp, hchoose,
    kuhnFaceLiftCellComputable_eq]

/-- Every downward edge from a negative rainbow lower cell is enumerated
by decoding the zero facet of its upper lift. -/
theorem KuhnNestedColoring.outgoingCandidates_downward {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (hj : j.val + 1 < n) (c : Cell (j.val + 1) q)
    (hp : SpernerND.isPanchromatic
      (C.color j).color c.simplexVerts)
    (m : Fin (j.val + 2))
    (hneg : C.rawSignedPort ⟨j, (c, m)⟩ < 0) :
    some ⟨j, c⟩ ∈
      C.outgoingCandidates
        (some ⟨⟨j.val + 1, hj⟩, kuhnFaceLiftCell c⟩) := by
  have hm : kuhnSignedFacet (C.color j).color c m < 0 := hneg
  have hchoose : kuhnNegativeDoorComparison? (C.color j).color c = some m := by
    rw [kuhnNegativeDoorComparison?_eq]
    exact kuhnNegativeDoor?_of_negative (C.color j).color c m hm
  simp [KuhnNestedColoring.outgoingCandidates,
    KuhnNestedColoring.outgoingDownwardCandidate?,
    kuhnDownwardCandidate?_lift j hj c, hp, hchoose]

end FairDivision.FE
