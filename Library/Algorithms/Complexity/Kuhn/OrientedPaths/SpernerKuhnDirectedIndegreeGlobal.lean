import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedIndegreeCell
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedSourceArrival
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedSource

/-!
# Global indegree bound for the recursive Kuhn graph

The canonical bottom cell has only the external incoming edge. All other
incoming pairs are cell-to-cell and covered by the nine-case local theorem.
This is a graph property, not a polynomial-time pointer implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every recursive Kuhn state has at most one incoming neighbor. -/
theorem KuhnNestedEdge.predecessor_unique {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (t s₁ s₂ : KuhnRecursiveState n q)
    (h₁ : KuhnNestedEdge C s₁ t)
    (h₂ : KuhnNestedEdge C s₂ t) : s₁ = s₂ := by
  cases s₁ with
  | none =>
      cases h₁ with
      | source hn hq =>
          exact (KuhnNestedEdge.canonical_source_predecessor_unique
            C hn hq s₂ h₂).symm
  | some jc₁ =>
      cases s₂ with
      | none =>
          cases h₂ with
          | source hn hq =>
              exact KuhnNestedEdge.canonical_source_predecessor_unique
                C hn hq (some jc₁) h₁
      | some jc₂ =>
          cases t with
          | none =>
              exact False.elim ((KuhnNestedEdge.no_edge_into_source C
                (some jc₁)) h₁)
          | some jc =>
              rcases jc with ⟨j, c⟩
              congr 1
              exact KuhnNestedEdge.cell_predecessor_unique
                C j c jc₁ jc₂ h₁ h₂

end FairDivision.FE
