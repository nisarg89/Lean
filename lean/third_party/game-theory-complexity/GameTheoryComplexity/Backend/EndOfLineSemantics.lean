module
public import GameTheoryComplexity.Backend.CircuitVectorSemantics
public import GameTheory.Math.EndOfLineNormalization

/-! Existing End-of-Line definitions, without circuit machine/FNP proofs. -/
@[expose] public section
namespace GameTheory.Complexity.Backend
open _root_.Complexity

/-- The width is encoded in unary, independently of the ruler's bit values. -/
def endOfLineWidth (input : List Bool) : ℕ := (pairFst input).length

/-- The distinguished all-zero vertex. -/
def endOfLineOrigin (input : List Bool) : List Bool :=
  List.replicate (endOfLineWidth input) false

/-- The total predecessor pointer selected by the first circuit vector. -/
def endOfLinePredecessor (input vertex : List Bool) : List Bool :=
  evaluateCircuitVector (pairFst (pairSnd input)) vertex

/-- The total successor pointer selected by the second circuit vector. -/
def endOfLineSuccessor (input vertex : List Bool) : List Bool :=
  evaluateCircuitVector (pairSnd (pairSnd input)) vertex

/-- Canonical serialization of an instance, with a linear-size width ruler. -/
def encodeEndOfLine (width : ℕ) (predecessors successors : List (List Bool)) : List Bool :=
  pair (List.replicate width true)
    (pair (encodeVectorCodes predecessors) (encodeVectorCodes successors))

/-- The origin is a genuine source, including agreement across its outgoing edge. -/
def endOfLineSourceValid (input : List Bool) : Prop :=
  endOfLinePredecessor input (endOfLineOrigin input) = endOfLineOrigin input ∧
    endOfLineSuccessor input (endOfLineOrigin input) ≠ endOfLineOrigin input ∧
    endOfLinePredecessor input
      (endOfLineSuccessor input (endOfLineOrigin input)) = endOfLineOrigin input

/-- An exact-width endpoint different from the promised source; invalid source
promises instead accept only the empty witness. -/
def endOfLineRelation (input witness : List Bool) : Prop :=
  (endOfLineSourceValid input ∧ witness.length = endOfLineWidth input ∧
    witness ≠ endOfLineOrigin input ∧
    GameTheory.Math.EndOfLine.IsEndpoint
      (endOfLinePredecessor input) (endOfLineSuccessor input) witness) ∨
    (¬endOfLineSourceValid input ∧ witness = [])

end GameTheory.Complexity.Backend
