import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnListPointerSpec

/-!
# Local candidate search for the semantic recursive Kuhn pointers

This optional bridge isolates the finite algorithmic work from the classical
edge selectors. A future constructor must enumerate only the neighboring
lateral and vertical cells and implement each edge test using the FE label
oracle. The structure here does not assert a polynomial bound or FP membership.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Finite candidate and Boolean edge tests for both directed pointer
orientations. A later implementation must construct these lists locally and
prove an explicit polynomial length and machine-time bound. -/
structure KuhnLocalCandidateSearch {n q : ℕ} (C : KuhnNestedColoring n q) where
  successors : KuhnRecursiveState n q → List (KuhnRecursiveState n q)
  predecessors : KuhnRecursiveState n q → List (KuhnRecursiveState n q)
  successorTest : KuhnRecursiveState n q → KuhnRecursiveState n q → Bool
  predecessorTest : KuhnRecursiveState n q → KuhnRecursiveState n q → Bool
  successorSound : ∀ s t, successorTest s t = true → KuhnNestedEdge C s t
  predecessorSound : ∀ s t, predecessorTest s t = true → KuhnNestedEdge C t s
  successorComplete : ∀ s t, KuhnNestedEdge C s t →
    t ∈ successors s ∧ successorTest s t = true
  predecessorComplete : ∀ s t, KuhnNestedEdge C t s →
    t ∈ predecessors s ∧ predecessorTest s t = true

/-- The executable list scan for an outgoing local edge. -/
def KuhnLocalCandidateSearch.successor? {n q : ℕ} {C : KuhnNestedColoring n q}
    (A : KuhnLocalCandidateSearch C) (s : KuhnRecursiveState n q) :
    Option (KuhnRecursiveState n q) :=
  (A.successors s).find? (A.successorTest s)

/-- The executable list scan for an incoming local edge. -/
def KuhnLocalCandidateSearch.predecessor? {n q : ℕ} {C : KuhnNestedColoring n q}
    (A : KuhnLocalCandidateSearch C) (s : KuhnRecursiveState n q) :
    Option (KuhnRecursiveState n q) :=
  (A.predecessors s).find? (A.predecessorTest s)

/-- Any candidate returned by the outgoing scan is a real graph edge. -/
theorem KuhnLocalCandidateSearch.successor?_sound {n q : ℕ}
    {C : KuhnNestedColoring n q} (A : KuhnLocalCandidateSearch C)
    (s t : KuhnRecursiveState n q) (h : A.successor? s = some t) :
    KuhnNestedEdge C s t := by
  exact A.successorSound s t (List.find?_some h)

/-- Any candidate returned by the incoming scan is a real graph edge. -/
theorem KuhnLocalCandidateSearch.predecessor?_sound {n q : ℕ}
    {C : KuhnNestedColoring n q} (A : KuhnLocalCandidateSearch C)
    (s t : KuhnRecursiveState n q) (h : A.predecessor? s = some t) :
    KuhnNestedEdge C t s := by
  exact A.predecessorSound s t (List.find?_some h)

/-- A genuine outgoing edge forces the scan to return some candidate. -/
theorem KuhnLocalCandidateSearch.successor?_isSome {n q : ℕ}
    {C : KuhnNestedColoring n q} (A : KuhnLocalCandidateSearch C)
    (s t : KuhnRecursiveState n q) (h : KuhnNestedEdge C s t) :
    (A.successor? s).isSome := by
  apply List.find?_isSome.mpr
  obtain ⟨hm, ht⟩ := A.successorComplete s t h
  exact ⟨t, hm, ht⟩

/-- A genuine incoming edge forces the scan to return some candidate. -/
theorem KuhnLocalCandidateSearch.predecessor?_isSome {n q : ℕ}
    {C : KuhnNestedColoring n q} (A : KuhnLocalCandidateSearch C)
    (s t : KuhnRecursiveState n q) (h : KuhnNestedEdge C t s) :
    (A.predecessor? s).isSome := by
  apply List.find?_isSome.mpr
  obtain ⟨hm, ht⟩ := A.predecessorComplete s t h
  exact ⟨t, hm, ht⟩

/-- Once the local candidate generator covers every graph edge, its outgoing
scan is extensionally the classical semantic pointer. -/
theorem KuhnLocalCandidateSearch.successor?_eq_spec {n q : ℕ}
    {C : KuhnNestedColoring n q} (A : KuhnLocalCandidateSearch C)
    (s : KuhnRecursiveState n q) :
    A.successor? s = C.successorState? s := by
  cases h : A.successor? s with
  | none =>
      symm
      apply (C.successorState?_eq_none_iff s).2
      rintro ⟨t, ht⟩
      have hi := A.successor?_isSome s t ht
      simp [h] at hi
  | some t =>
      exact (C.successorState?_eq_of_edge s t
        (A.successor?_sound s t h)).symm

/-- The analogous completeness bridge for the incoming local scan. -/
theorem KuhnLocalCandidateSearch.predecessor?_eq_spec {n q : ℕ}
    {C : KuhnNestedColoring n q} (A : KuhnLocalCandidateSearch C)
    (s : KuhnRecursiveState n q) :
    A.predecessor? s = C.predecessorState? s := by
  cases h : A.predecessor? s with
  | none =>
      symm
      apply (C.predecessorState?_eq_none_iff s).2
      rintro ⟨t, ht⟩
      have hi := A.predecessor?_isSome s t ht
      simp [h] at hi
  | some t =>
      exact (C.predecessorState?_eq_of_edge t s
        (A.predecessor?_sound s t h)).symm

end FairDivision.FE
