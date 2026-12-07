import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnWordEOLRecovery
import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnListPointerSpec

/-!
# Raw Boolean-list End-of-Line answers recover rainbow cells

The optional GameTheory pointer compiler evaluates Boolean-list pointers.
For an exact-width list, the compiled list/word round trip transports a raw
pointer mismatch to the fixed-word EOL instance. The word recovery theorem
then yields a top-dimensional rainbow Kuhn cell. This bridge is semantic;
the FE list pointers remain noncomputable specifications.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- Any exact-width non-source Boolean-list mismatch under FE's semantic
pointers decodes to a panchromatic top-dimensional Kuhn cell. -/
theorem KuhnNestedColoring.listEOLSolution_retained_top_rainbow {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q)
    (l : List Bool) (hlen : l.length = kuhnNestedWordBits n q)
    (hsource : l ≠ kuhnRecursiveStateToList (none : KuhnRecursiveState n q))
    (hmismatch :
      C.predecessorListSpec (C.successorListSpec l) ≠ l ∨
      C.successorListSpec (C.predecessorListSpec l) ≠ l) :
    ∃ (j : Fin n) (c : Cell (j.val + 1) q),
      kuhnRecursiveStateToList (some ⟨j,c⟩) = l ∧
      j.val + 1 = n ∧
      isPanchromatic (C.color j).color c.simplexVerts := by
  let w : EOLWord (kuhnNestedWordBits n q) := eolWordOfList l hlen
  have hl : eolWordToList w = l := eolWordToList_ofList l hlen
  have hword : (C.wordEOLInstance hn hq).IsSolution w := by
    change w ≠ kuhnRecursiveStateWord (none : KuhnRecursiveState n q) ∧
      (C.predecessorWordSpec (C.successorWordSpec w) ≠ w ∨
        C.successorWordSpec (C.predecessorWordSpec w) ≠ w)
    constructor
    · intro hw
      apply hsource
      rw [← hl, hw]
      rfl
    · rcases hmismatch with hm | hm
      · left
        intro hcomp
        apply hm
        calc
          C.predecessorListSpec (C.successorListSpec l) =
              C.predecessorListSpec (C.successorListSpec (eolWordToList w)) := by rw [hl]
          _ = C.predecessorListSpec (eolWordToList (C.successorWordSpec w)) := by
              rw [C.successorListSpec_toList]
          _ = eolWordToList (C.predecessorWordSpec (C.successorWordSpec w)) := by
              rw [C.predecessorListSpec_toList]
          _ = eolWordToList w := congrArg eolWordToList hcomp
          _ = l := hl
      · right
        intro hcomp
        apply hm
        calc
          C.successorListSpec (C.predecessorListSpec l) =
              C.successorListSpec (C.predecessorListSpec (eolWordToList w)) := by rw [hl]
          _ = C.successorListSpec (eolWordToList (C.predecessorWordSpec w)) := by
              rw [C.predecessorListSpec_toList]
          _ = eolWordToList (C.successorWordSpec (C.predecessorWordSpec w)) := by
              rw [C.successorListSpec_toList]
          _ = eolWordToList w := congrArg eolWordToList hcomp
          _ = l := hl
  obtain ⟨j,c,hc,hd,hpan⟩ := C.wordEOLSolution_retained_top_rainbow hn hq w hword
  refine ⟨j,c,?_,hd,hpan⟩
  exact (congrArg eolWordToList hc).trans hl


/-- The older existence-only statement follows by forgetting the actual
word decoding equation. -/
theorem KuhnNestedColoring.listEOLSolution_top_rainbow {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q)
    (l : List Bool) (hlen : l.length = kuhnNestedWordBits n q)
    (hsource : l ≠ kuhnRecursiveStateToList (none : KuhnRecursiveState n q))
    (hmismatch : C.predecessorListSpec (C.successorListSpec l) ≠ l ∨
      C.successorListSpec (C.predecessorListSpec l) ≠ l) :
    ∃ (j : Fin n) (c : Cell (j.val + 1) q),
      j.val + 1 = n ∧ isPanchromatic (C.color j).color c.simplexVerts := by
  obtain ⟨j,c,_,hd,hc⟩ := C.listEOLSolution_retained_top_rainbow
    hn hq l hlen hsource hmismatch
  exact ⟨j,c,hd,hc⟩

end FairDivision.FE
