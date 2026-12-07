import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedSelection
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedOutdegreeGlobal

/-!
# Exact mathematical successor specification

The classical optional selector agrees with every directed edge because the
graph has global outdegree at most one. This does not certify the runtime of
any executable pointer implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The optional successor selector returns exactly the endpoint of any
specified directed edge. -/
theorem KuhnNestedColoring.successorState?_eq_of_edge {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (s t : KuhnRecursiveState n q)
    (h : KuhnNestedEdge C s t) :
    C.successorState? s = some t := by
  apply C.successorState?_eq_of_unique s t h
  intro u hu
  exact KuhnNestedEdge.successor_unique C s u t hu h

end FairDivision.FE
