module
public import GameTheoryComplexity.Backend.EndOfLineSemantics

/-! Existing asymmetric raw-End-of-Line relation. -/
@[expose] public section
namespace GameTheory.Complexity.Backend
open _root_.Complexity

/-- The standard source promise does not require the first edge to be consistent. -/
def rawEndOfLineSourceValid (input : List Bool) : Prop :=
  endOfLinePredecessor input (endOfLineOrigin input) = endOfLineOrigin input ∧
    endOfLineSuccessor input (endOfLineOrigin input) ≠ endOfLineOrigin input

/-- Exact-width asymmetric pointer inconsistencies; failed source promises
instead accept only the empty word. -/
def rawEndOfLineRelation (input witness : List Bool) : Prop :=
  (rawEndOfLineSourceValid input ∧ witness.length = endOfLineWidth input ∧
    GameTheory.Math.EndOfLine.RawWitness (endOfLinePredecessor input)
      (endOfLineSuccessor input) (endOfLineOrigin input) witness) ∨
    (¬rawEndOfLineSourceValid input ∧ witness = [])

end GameTheory.Complexity.Backend
