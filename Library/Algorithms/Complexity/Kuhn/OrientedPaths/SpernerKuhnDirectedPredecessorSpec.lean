import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedSelection
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedIndegreeGlobal

/-!
# Exact mathematical predecessor specification

The optional classical selector agrees with every incoming edge by global
indegree uniqueness. This makes no machine-runtime claim.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The predecessor selector returns exactly the source of any specified
directed edge. -/
theorem KuhnNestedColoring.predecessorState?_eq_of_edge {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (s t : KuhnRecursiveState n q)
    (h : KuhnNestedEdge C s t) :
    C.predecessorState? t = some s := by
  apply C.predecessorState?_eq_of_unique t s h
  intro u hu
  exact KuhnNestedEdge.predecessor_unique C t u s hu h

end FairDivision.FE
