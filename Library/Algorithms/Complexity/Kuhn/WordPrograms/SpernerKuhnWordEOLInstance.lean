import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnWordPointerSpec
import Algorithms.Complexity.EndOfLine.Words.EndOfLineFiniteCircuit

/-!
# The recursive Kuhn graph as a raw finite End-of-Line word instance

The already compiled semantic word pointers satisfy the standard promised
source edge. This is a finite mathematical instance; its pointers are
noncomputable specifications, not a polynomial-time circuit generator.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The canonical source and semantic word pointers form a promised raw
End-of-Line instance whenever dimension and grid scale are positive. -/
noncomputable def KuhnNestedColoring.wordEOLInstance {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q) :
    FiniteEOLInstance (kuhnNestedWordBits n q) :=
  { successor := C.successorWordSpec
    predecessor := C.predecessorWordSpec
    source := kuhnRecursiveStateWord (none : KuhnRecursiveState n q)
    sourcePred := C.predecessorWordSpec_source
    sourceMoves := by
      rw [C.successorWordSpec_source hn hq]
      intro heq
      have hs := kuhnRecursiveStateWord_injective heq
      cases hs
    firstEdgeValid := by
      rw [C.successorWordSpec_source hn hq]
      exact C.predecessorWordSpec_of_edge
        none (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩)
        (KuhnNestedEdge.source hn hq) }

end FairDivision.FE
