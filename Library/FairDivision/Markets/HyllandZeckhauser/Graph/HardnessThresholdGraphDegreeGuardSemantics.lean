import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphUnrestrictedPreprocessRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphAdmissibilityDecision
import Mathlib.Tactic

/-!
# Exact predicate checked by the reusable FE graph degree guard

The market promise is positive vertex count, incoming degree at most
two, and outgoing degree between one and two. The unrestricted graph
preprocessor writes those degrees into two numeric arrays. These
lemmas express the promise as a prefix predicate for a fixed counted
array scan, including its empty-graph default.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphDegreeGuardSemantics

/-- The local degree condition checked for one vertex. -/
def vertexDegreeOK {n : ℕ}
    (G : ThresholdGraph n) (v : Fin n) : Prop :=
  (G.inNeighbors v).card ≤ 2 ∧
  1 ≤ (G.outNeighbors v).card ∧
  (G.outNeighbors v).card ≤ 2

/-- The invariant of a scan over the first `i` vertex indices. -/
def degreePrefixOK {n : ℕ}
    (G : ThresholdGraph n) (i : ℕ) : Prop :=
  ∀ v : Fin n, v.val < i → vertexDegreeOK G v

/-- The empty prefix is always valid. -/
theorem degreePrefixOK_zero {n : ℕ}
    (G : ThresholdGraph n) :
    degreePrefixOK G 0 := by
  intro v hv
  omega

/-- A prefix extends by one vertex exactly when that vertex satisfies
the three degree inequalities. -/
theorem degreePrefixOK_succ {n : ℕ}
    (G : ThresholdGraph n) (i : ℕ)
    (hi : i < n) :
    degreePrefixOK G (i + 1) ↔
      degreePrefixOK G i ∧
      vertexDegreeOK G ⟨i, hi⟩ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro v hv
      exact h v (by omega)
    · exact h ⟨i, hi⟩ (Nat.lt_succ_self i)
  · rintro ⟨hprefix, hcurrent⟩ v hv
    by_cases hvi : v.val < i
    · exact hprefix v hvi
    · have heq : v.val = i := by omega
      have hvEq : v = ⟨i, hi⟩ := Fin.ext heq
      rw [hvEq]
      exact hcurrent

/-- The completed prefix is precisely the vertex part of the public
graph admissibility promise. -/
theorem admissible_iff_degreePrefixOK {n : ℕ}
    (G : ThresholdGraph n) :
    G.IsAdmissible ↔
      0 < n ∧ degreePrefixOK G n := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro v _
    exact ⟨h.2.1 v, (h.2.2 v).1,
      (h.2.2 v).2⟩
  · rintro ⟨hpositive, hprefix⟩
    refine ⟨hpositive, ?_, ?_⟩
    · intro v
      exact (hprefix v v.isLt).1
    · intro v
      exact ⟨(hprefix v v.isLt).2.1,
        (hprefix v v.isLt).2.2⟩

/-- The value read from the computed outgoing-degree array is exactly
the corresponding graph-theoretic degree. -/
theorem outgoing_word_at {n : ℕ}
    (G : ThresholdGraph n) (v : Fin n) :
    (graphOutDegreeWords G).getD v.val 0 =
      (G.outNeighbors v).card := by
  rw [List.getD_eq_getElem _ _
    (by simpa [graphOutDegreeWords_length] using v.isLt)]
  exact graphOutDegreeWords_at G v

/-- The same exact cell equation for incoming degrees. -/
theorem incoming_word_at {n : ℕ}
    (G : ThresholdGraph n) (v : Fin n) :
    (graphInDegreeWords G).getD v.val 0 =
      (G.inNeighbors v).card := by
  rw [List.getD_eq_getElem _ _
    (by simpa [graphInDegreeWords_length] using v.isLt)]
  exact graphInDegreeWords_at G v

/-- The local guard's three numeric array comparisons are equivalent
to the corresponding graph-neighborhood bounds. -/
theorem vertexDegreeOK_iff_arrayWords {n : ℕ}
    (G : ThresholdGraph n) (v : Fin n) :
    vertexDegreeOK G v ↔
      (graphInDegreeWords G).getD v.val 0 ≤ 2 ∧
      1 ≤ (graphOutDegreeWords G).getD v.val 0 ∧
      (graphOutDegreeWords G).getD v.val 0 ≤ 2 := by
  rw [incoming_word_at G v, outgoing_word_at G v]
  rfl

end GraphDegreeGuardSemantics
end FairDivision.FE.Hardness
