import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnOutgoingCandidates

/-!
# Correctness of the constructive negative lateral edge list

A candidate emitted by the finite negative-door scan is exactly a lateral
edge of the nested graph. This is the first case of outgoing-list soundness
and completeness. The focused axiom audit compiles.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The external source emits exactly its canonical first cell. -/
theorem KuhnNestedColoring.outgoingCandidates_source {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q) :
    C.outgoingCandidates none =
      [some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩] := by
  simp [KuhnNestedColoring.outgoingCandidates, hn, hq]

/-- Every emitted negative lateral candidate is a genuine directed edge. -/
theorem KuhnNestedColoring.outgoingLateralCandidates_sound {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (c : Cell (j.val + 1) q) (t : KuhnRecursiveState n q)
    (ht : t ∈ C.outgoingLateralCandidates j c) :
    KuhnNestedEdge C (some ⟨j, c⟩) t := by
  obtain ⟨m, _, hm⟩ := List.mem_filterMap.mp ht
  by_cases hneg : kuhnSignedFacetComparison (C.color j).color c m < 0
  · simp only [if_pos hneg] at hm
    cases hn : kuhnFacetNeighbor? c m with
    | none => simp [hn] at hm
    | some c' =>
        have htarget : t = some ⟨j, c'⟩ := by
          simpa [hn] using hm.symm
        subst t
        have hraw : C.rawSignedPort ⟨j, (c, m)⟩ < 0 := by
          change kuhnSignedFacet (C.color j).color c m < 0
          rw [kuhnSignedFacet_eq_comparison]
          exact hneg
        exact KuhnNestedEdge.lateral j c c' m hraw hn
  · simp [hneg] at hm

/-- Every genuine negative lateral edge appears in the finite scan. -/
theorem KuhnNestedColoring.outgoingLateralCandidates_complete {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (c c' : Cell (j.val + 1) q) (m : Fin (j.val + 2))
    (hneg : C.rawSignedPort ⟨j, (c, m)⟩ < 0)
    (hn : kuhnFacetNeighbor? c m = some c') :
    some ⟨j, c'⟩ ∈ C.outgoingLateralCandidates j c := by
  apply List.mem_filterMap.mpr
  refine ⟨m, List.mem_finRange m, ?_⟩
  have hcomp : kuhnSignedFacetComparison (C.color j).color c m < 0 := by
    change kuhnSignedFacet (C.color j).color c m < 0 at hneg
    rw [kuhnSignedFacet_eq_comparison] at hneg
    exact hneg
  simp [KuhnNestedColoring.outgoingLateralCandidates, hcomp, hn]

end FairDivision.FE
