import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedOutdegree

/-!
# Global outdegree bound for the recursive Kuhn graph

The cell case is the nine-pairing theorem. The external source has only its
prescribed one-dimensional edge. This is a mathematical graph property, not
an executable polynomial-time pointer.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every recursive Kuhn state has at most one outgoing neighbor. -/
theorem KuhnNestedEdge.successor_unique {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (s t₁ t₂ : KuhnRecursiveState n q)
    (h₁ : KuhnNestedEdge C s t₁)
    (h₂ : KuhnNestedEdge C s t₂) : t₁ = t₂ := by
  cases s with
  | none =>
      cases h₁ <;> cases h₂ <;> rfl
  | some jc =>
      rcases jc with ⟨j, c⟩
      exact KuhnNestedEdge.cell_successor_unique C j c t₁ t₂ h₁ h₂

end FairDivision.FE
