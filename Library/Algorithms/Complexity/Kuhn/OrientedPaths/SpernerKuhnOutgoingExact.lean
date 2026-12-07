import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnOutgoingDownwardSound

/-!
# Exact constructive Boolean test for the nested Kuhn edge relation

The outgoing list enumerates every edge and emits only actual graph edges.
The canonical-word membership test therefore decides the directed relation.
This mathematical decision theorem is distinct from a uniform FP runtime
certificate for the word-level implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every entry in the oriented candidate list is a genuine graph edge. -/
theorem KuhnNestedColoring.outgoingCandidates_sound {n q : ℕ}
    (C : KuhnNestedColoring n q) (s t : KuhnRecursiveState n q)
    (ht : t ∈ C.outgoingCandidates s) : KuhnNestedEdge C s t := by
  cases s with
  | none =>
      by_cases hn : 0 < n
      · by_cases hq : 0 < q
        · have heq : t = some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩ := by
            simpa [KuhnNestedColoring.outgoingCandidates, hn, hq] using ht
          subst t
          exact KuhnNestedEdge.source hn hq
        · simp [KuhnNestedColoring.outgoingCandidates, hn, hq] at ht
      · simp [KuhnNestedColoring.outgoingCandidates, hn] at ht
  | some sc =>
      obtain ⟨j, c⟩ := sc
      simp only [KuhnNestedColoring.outgoingCandidates,
        List.mem_append, Option.mem_toList] at ht
      rcases ht with (hlat | hup) | hdown
      · exact C.outgoingLateralCandidates_sound j c t hlat
      · exact C.outgoingUpwardCandidate?_sound j c t hup
      · exact C.outgoingDownwardCandidate?_sound j c t hdown

/-- Every mathematical directed edge is emitted by the finite list. -/
theorem KuhnNestedColoring.outgoingCandidates_complete {n q : ℕ}
    (C : KuhnNestedColoring n q) {s t : KuhnRecursiveState n q}
    (h : KuhnNestedEdge C s t) : t ∈ C.outgoingCandidates s := by
  cases h with
  | source hn hq =>
      simp [KuhnNestedColoring.outgoingCandidates, hn, hq]
  | lateral j c c' m hneg hn =>
      have hlat := C.outgoingLateralCandidates_complete j c c' m hneg hn
      simp [KuhnNestedColoring.outgoingCandidates, hlat]
  | upward j hj c m hp hpos =>
      exact C.outgoingCandidates_upward j hj c hp m hpos
  | downward j hj c m hp hneg =>
      exact C.outgoingCandidates_downward j hj c hp m hneg

/-- The executable list-and-word Boolean exactly decides the mathematical
nested directed-edge relation. This theorem does not assert FP runtime. -/
theorem KuhnNestedColoring.outgoingEdgeBool_eq_true_iff_edge {n q : ℕ}
    (C : KuhnNestedColoring n q) (s t : KuhnRecursiveState n q) :
    C.outgoingEdgeBool s t = true ↔ KuhnNestedEdge C s t := by
  rw [C.outgoingEdgeBool_eq_true_iff_mem s t]
  exact ⟨C.outgoingCandidates_sound s t, C.outgoingCandidates_complete⟩

/-- The concrete list and exact Boolean tests instantiate the local
mathematical pointer interface. -/
def KuhnNestedColoring.concreteLocalEdgeDecision {n q : ℕ}
    (C : KuhnNestedColoring n q) : KuhnLocalEdgeDecision C where
  outgoing := C.outgoingEdgeBool
  incoming := C.incomingEdgeBool
  outgoing_iff := C.outgoingEdgeBool_eq_true_iff_edge
  incoming_iff := by
    intro s t
    exact C.outgoingEdgeBool_eq_true_iff_edge t s

/-- The concrete finite outgoing scan equals the semantic successor. -/
theorem KuhnNestedColoring.concreteSuccessor_eq_spec {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q) :
    (C.concreteLocalEdgeDecision.toCandidateSearch).successor? s =
      C.successorState? s :=
  C.concreteLocalEdgeDecision.successor_eq_spec s

/-- The concrete finite incoming scan equals the semantic predecessor. -/
theorem KuhnNestedColoring.concretePredecessor_eq_spec {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q) :
    (C.concreteLocalEdgeDecision.toCandidateSearch).predecessor? s =
      C.predecessorState? s :=
  C.concreteLocalEdgeDecision.predecessor_eq_spec s

end FairDivision.FE
