import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnLocalCandidates
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnLocalCandidateSearch

/-!
# Exact semantic pointer agreement for explicit local candidates

The candidate enumeration is concrete and bounded by the local cell dimension.
A Boolean test that decides the directed edge relation on those candidates
can be plugged into the generic finite scan; the resulting pointers equal the
classical semantic specification on every state. Constructing the test from
FE labels and proving its uniform FP cost remain separate obligations.

The concrete list and conditional pointer agreement have a focused Lean axiom audit.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The remaining Boolean decision layer for directed local candidates. The
functions themselves are data; the fields assert exact edge semantics. -/
structure KuhnLocalEdgeDecision {n q : ℕ} (C : KuhnNestedColoring n q) where
  outgoing : KuhnRecursiveState n q → KuhnRecursiveState n q → Bool
  incoming : KuhnRecursiveState n q → KuhnRecursiveState n q → Bool
  outgoing_iff : ∀ s t, outgoing s t = true ↔ KuhnNestedEdge C s t
  incoming_iff : ∀ s t, incoming s t = true ↔ KuhnNestedEdge C t s

/-- Plug the explicit neighboring-cell list into the finite scan interface. -/
def KuhnLocalEdgeDecision.toCandidateSearch {n q : ℕ}
    {C : KuhnNestedColoring n q} (D : KuhnLocalEdgeDecision C) :
    KuhnLocalCandidateSearch C where
  successors := kuhnLocalNeighborCandidates
  predecessors := kuhnLocalNeighborCandidates
  successorTest := D.outgoing
  predecessorTest := D.incoming
  successorSound := by
    intro s t h
    exact (D.outgoing_iff s t).mp h
  predecessorSound := by
    intro s t h
    exact (D.incoming_iff s t).mp h
  successorComplete := by
    intro s t h
    exact ⟨h.target_mem_localCandidates, (D.outgoing_iff s t).mpr h⟩
  predecessorComplete := by
    intro s t h
    exact ⟨h.source_mem_localCandidates, (D.incoming_iff s t).mpr h⟩

/-- The explicit local-candidate outgoing scan agrees with the semantic
successor for every state, including the source and malformed states. -/
theorem KuhnLocalEdgeDecision.successor_eq_spec {n q : ℕ}
    {C : KuhnNestedColoring n q} (D : KuhnLocalEdgeDecision C)
    (s : KuhnRecursiveState n q) :
    (D.toCandidateSearch).successor? s = C.successorState? s :=
  (D.toCandidateSearch).successor?_eq_spec s

/-- The incoming scan likewise agrees with the semantic predecessor. -/
theorem KuhnLocalEdgeDecision.predecessor_eq_spec {n q : ℕ}
    {C : KuhnNestedColoring n q} (D : KuhnLocalEdgeDecision C)
    (s : KuhnRecursiveState n q) :
    (D.toCandidateSearch).predecessor? s = C.predecessorState? s :=
  (D.toCandidateSearch).predecessor?_eq_spec s

end FairDivision.FE
