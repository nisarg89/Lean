module
public import Complexitylib.Circuits.Encoding.Family.Defs
public import Mathlib.Logic.Function.Iterate

/-! Existing circuit-vector semantics, without evaluator machine proofs. -/
@[expose] public section
namespace GameTheory.Complexity.Backend
open _root_.Complexity

/-- A right-nested list of self-delimiting tagged circuit codewords. -/
def encodeVectorCodes : List (List Bool) → List Bool
  | [] => []
  | code :: codes => pair code (encodeVectorCodes codes)

/-- Locate one output circuit using a unary position, defaulting a missing code to empty. -/
def circuitVectorCodeAt (codes : List Bool) (i : ℕ) : List Bool :=
  pairFst (pairSnd^[i] codes)

/-- Total evaluation with exactly one output per vertex bit. -/
def evaluateCircuitVector (codes vertex : List Bool) : List Bool :=
  (List.range vertex.length).map fun i =>
    (CircuitCode.evalFamilyCode (circuitVectorCodeAt codes i) vertex).getD false

end GameTheory.Complexity.Backend
