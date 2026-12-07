import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore
import Algorithms.Complexity.EndOfLine.Words.EndOfLineFiniteCircuit

/-!
# Finite End-of-Line instances represented by actual Boolean circuits

The existing finite End-of-Line relation uses arbitrary word functions.
This bridge restricts those functions to evaluations of finite straight-line
Boolean circuits. Polynomial circuit generation for the Sperner triangulation
and a bit-costed reduction are separate tasks.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A circuit-coded End-of-Line instance with the standard initial-edge
promise. -/
structure CircuitEOLInstance (bits gs gp : ℕ) where
  circuits : EOLCircuitPair bits gs gp
  source : EOLWord bits
  sourcePred : circuits.predecessorFun source = source
  sourceMoves : circuits.successorFun source ≠ source
  firstEdgeValid :
    circuits.predecessorFun (circuits.successorFun source) = source

/-- Forget circuit syntax to obtain the finite EOL relation. -/
def CircuitEOLInstance.toFiniteEOLInstance {bits gs gp : ℕ}
    (E : CircuitEOLInstance bits gs gp) : FiniteEOLInstance bits :=
  { successor := E.circuits.successorFun
    predecessor := E.circuits.predecessorFun
    source := E.source
    sourcePred := E.sourcePred
    sourceMoves := E.sourceMoves
    firstEdgeValid := E.firstEdgeValid }

/-- The circuit-coded End-of-Line search relation is total. -/
theorem CircuitEOLInstance.exists_solution {bits gs gp : ℕ}
    (E : CircuitEOLInstance bits gs gp) :
    ∃ v : EOLWord bits,
      E.toFiniteEOLInstance.IsSolution v :=
  E.toFiniteEOLInstance.exists_solution

end FairDivision.FE
