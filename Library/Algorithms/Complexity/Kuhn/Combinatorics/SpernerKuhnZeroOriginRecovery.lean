import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnListOriginShift

/-!
# Recover a rainbow cell from a zero-origin Boolean-list mismatch

GameTheory's raw End-of-Line relation uses the all-zero word as the
external source. The first-bit conjugation gives FE's recursive Kuhn graph
that exact source without changing its edges or raw mismatch endpoints.
This is mathematical solution transport; uniform FP implementations and the
external relation adapter are separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- A mutually consistent one-sided endpoint of arbitrary pointers has a
raw pointer mismatch. This is the elementary bridge from GameTheory's
`IsEndpoint` clauses to FE's already compiled recovery premise. -/
theorem rawMismatch_of_exclusiveIncidentEdge {α : Type*}
    (P S : α → α) (x : α)
    (h : ((S x ≠ x ∧ P (S x) = x) ∧
          ¬ (P x ≠ x ∧ S (P x) = x)) ∨
         ((P x ≠ x ∧ S (P x) = x) ∧
          ¬ (S x ≠ x ∧ P (S x) = x))) :
    P (S x) ≠ x ∨ S (P x) ≠ x := by
  by_cases hps : P (S x) = x
  · right
    intro hsp
    rcases h with ⟨hsucc, hnoPred⟩ | ⟨hpred, hnoSucc⟩
    · have hpx : P x = x := by
        by_contra hpx
        exact hnoPred ⟨hpx, hsp⟩
      have hsx : S x = x := by simpa [hpx] using hsp
      exact hsucc.1 hsx
    · have hsx : S x = x := by
        by_contra hsx
        exact hnoSucc ⟨hsx, hps⟩
      have hpx : P x = x := by simpa [hsx] using hps
      exact hpred.1 hpx
  · exact Or.inl hps

/-- The first-bit involution also takes GameTheory's zero origin back
to FE's canonical source. -/
theorem kuhnFlipSourceBit_zero_eq_source (n q : ℕ) :
    kuhnFlipSourceBit (List.replicate (kuhnNestedWordBits n q) false) =
      kuhnRecursiveStateToList (none : KuhnRecursiveState n q) := by
  have hs := congrArg kuhnFlipSourceBit (kuhnFlipSourceBit_source n q)
  simpa using hs.symm

/-- FE's exact list serialization distinguishes every recursive graph state. -/
theorem kuhnRecursiveStateToList_injective {n q : ℕ} :
    Function.Injective (kuhnRecursiveStateToList (n := n) (q := q)) := by
  intro s t h
  apply kuhnRecursiveStateWord_injective
  apply List.ofFn_injective
  simpa [kuhnRecursiveStateToList, eolWordToList] using h

/-- The shifted zero origin has a predecessor self-loop. -/
theorem KuhnNestedColoring.zeroOriginPredecessor_source {n q : ℕ}
    (C : KuhnNestedColoring n q) :
    kuhnConjugateSourceBit C.predecessorListSpec
        (List.replicate (kuhnNestedWordBits n q) false) =
      List.replicate (kuhnNestedWordBits n q) false := by
  simp [kuhnConjugateSourceBit, kuhnFlipSourceBit_zero_eq_source,
    C.predecessorListSpec_source, kuhnFlipSourceBit_source]

/-- The shifted zero origin has a genuine outgoing edge. -/
theorem KuhnNestedColoring.zeroOriginSuccessor_moves {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q) :
    kuhnConjugateSourceBit C.successorListSpec
        (List.replicate (kuhnNestedWordBits n q) false) ≠
      List.replicate (kuhnNestedWordBits n q) false := by
  rw [kuhnConjugateSourceBit, kuhnFlipSourceBit_zero_eq_source,
    C.successorListSpec_source hn hq]
  intro h
  have hf := congrArg kuhnFlipSourceBit h
  rw [kuhnFlipSourceBit_flip, kuhnFlipSourceBit_zero_eq_source] at hf
  have hs := kuhnRecursiveStateToList_injective hf
  cases hs

/-- The shifted source's outgoing edge returns under its predecessor. -/
theorem KuhnNestedColoring.zeroOriginFirstEdge_valid {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q) :
    kuhnConjugateSourceBit C.predecessorListSpec
      (kuhnConjugateSourceBit C.successorListSpec
        (List.replicate (kuhnNestedWordBits n q) false)) =
      List.replicate (kuhnNestedWordBits n q) false := by
  rw [kuhnConjugateSourceBit_comp, kuhnFlipSourceBit_zero_eq_source,
    C.successorListSpec_source hn hq,
    C.predecessorListSpec_of_edge none
      (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩)
      (KuhnNestedEdge.source hn hq)]
  exact kuhnFlipSourceBit_source n q

/-- Any exact-width nonzero raw mismatch of the source-shifted semantic
Boolean-list pointers decodes to a top-dimensional rainbow Kuhn cell. -/
theorem KuhnNestedColoring.zeroOriginListEOLSolution_top_rainbow {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q)
    (l : List Bool) (hlen : l.length = kuhnNestedWordBits n q)
    (hzero : l ≠ List.replicate (kuhnNestedWordBits n q) false)
    (hmismatch :
      kuhnConjugateSourceBit C.predecessorListSpec
          (kuhnConjugateSourceBit C.successorListSpec l) ≠ l ∨
      kuhnConjugateSourceBit C.successorListSpec
          (kuhnConjugateSourceBit C.predecessorListSpec l) ≠ l) :
    ∃ (j : Fin n) (c : Cell (j.val + 1) q),
      j.val + 1 = n ∧
      isPanchromatic (C.color j).color c.simplexVerts := by
  have hlen' : (kuhnFlipSourceBit l).length = kuhnNestedWordBits n q := by
    simpa using hlen
  have hsource :
      kuhnFlipSourceBit l ≠
        kuhnRecursiveStateToList (none : KuhnRecursiveState n q) := by
    intro h
    apply hzero
    have hf := congrArg kuhnFlipSourceBit h
    rw [kuhnFlipSourceBit_flip, kuhnFlipSourceBit_source] at hf
    exact hf
  have hmismatch' :
      C.predecessorListSpec
          (C.successorListSpec (kuhnFlipSourceBit l)) ≠
        kuhnFlipSourceBit l ∨
      C.successorListSpec
          (C.predecessorListSpec (kuhnFlipSourceBit l)) ≠
        kuhnFlipSourceBit l :=
    (kuhnConjugateSourceBit_raw_mismatch
      C.predecessorListSpec C.successorListSpec l).mp hmismatch
  exact C.listEOLSolution_top_rainbow hn hq
    (kuhnFlipSourceBit l) hlen' hsource hmismatch'

end FairDivision.FE
