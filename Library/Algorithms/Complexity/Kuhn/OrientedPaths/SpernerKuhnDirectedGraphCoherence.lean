import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedSuccessorSpec
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedPredecessorSpec
import Algorithms.Complexity.EndOfLine.Words.EndOfLineCore

/-!
# Coherent mathematical pointers for the nested Kuhn graph

The partial selectors represent precisely the same directed relation. The
finite EOL parity theorem can therefore be applied to them. Their classical
definitions are still specifications, not polynomial-time circuits.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The mathematical successor and predecessor selectors are exactly
coherent on every pair of recursive Kuhn states. -/
theorem KuhnNestedColoring.exactCoherentPointers {n q : ℕ}
    (C : KuhnNestedColoring n q) :
    ExactCoherentPointers C.successorState? C.predecessorState? := by
  intro s t
  constructor
  · intro hs
    exact C.predecessorState?_eq_of_edge s t
      (C.successorState?_sound s t hs)
  · intro hp
    exact C.successorState?_eq_of_edge s t
      (C.predecessorState?_sound t s hp)

end FairDivision.FE
