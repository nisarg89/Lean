import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.RealArgmaxFewTies
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonEquationMatrix

/-!
# Maximizing recipients are constant on comparison sign faces

A face of the FE weight/potential arrangement is encoded by the signs of
one score comparison for each item and unordered agent pair. The full
hyperplane-arrangement enumeration and its running time are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

private def adjustedScore {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (α ξ : Fin n → ℝ)
    (g : Fin m) (i : Fin n) : ℝ :=
  α i * (v i g : ℝ) - ξ i

/-- The sign pattern of all itemwise pair comparisons, with one row for
each unordered pair. -/
noncomputable def comparisonFaceSign {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (α ξ : Fin n → ℝ) :
    ComparisonEquationRow n m → Ordering :=
  fun row => compare
    (adjustedScore v α ξ row.1 row.2.1.1)
    (adjustedScore v α ξ row.1 row.2.1.2)

private theorem adjustedScore_le_of_same_face {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (α ξ β ζ : Fin n → ℝ)
    (hsign : comparisonFaceSign v α ξ = comparisonFaceSign v β ζ)
    (g : Fin m) (i j : Fin n)
    (h : adjustedScore v β ζ g j ≤ adjustedScore v β ζ g i) :
    adjustedScore v α ξ g j ≤ adjustedScore v α ξ g i := by
  rcases lt_trichotomy i j with hij | hij | hji
  · let row : ComparisonEquationRow n m := ⟨g, ⟨(i, j), hij⟩⟩
    have heq := congrFun hsign row
    have hβ : compare (adjustedScore v β ζ g i)
        (adjustedScore v β ζ g j) ≠ .lt :=
      (compare_ge_iff_ge).2 h
    have hα : compare (adjustedScore v α ξ g i)
        (adjustedScore v α ξ g j) ≠ .lt := by
      change comparisonFaceSign v α ξ row ≠ .lt
      rw [heq]
      exact hβ
    exact (compare_ge_iff_ge).1 hα
  · subst j
    exact le_refl _
  · let row : ComparisonEquationRow n m := ⟨g, ⟨(j, i), hji⟩⟩
    have heq := congrFun hsign row
    have hβ : compare (adjustedScore v β ζ g j)
        (adjustedScore v β ζ g i) ≠ .gt :=
      (compare_le_iff_le).2 h
    have hα : compare (adjustedScore v α ξ g j)
        (adjustedScore v α ξ g i) ≠ .gt := by
      change comparisonFaceSign v α ξ row ≠ .gt
      rw [heq]
      exact hβ
    exact (compare_le_iff_le).1 hα

/-- On a comparison face, every item has exactly the same maximizing
recipient set. This includes lower-dimensional faces with ties. -/
theorem realMaximizingAgents_eq_of_comparisonFaceSign_eq {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (α ξ β ζ : Fin n → ℝ)
    (hsign : comparisonFaceSign v α ξ = comparisonFaceSign v β ζ)
    (g : Fin m) :
    realMaximizingAgents v α ξ g = realMaximizingAgents v β ζ g := by
  classical
  ext i
  simp only [realMaximizingAgents, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hi j
    exact adjustedScore_le_of_same_face v β ζ α ξ hsign.symm g i j (hi j)
  · intro hi j
    exact adjustedScore_le_of_same_face v α ξ β ζ hsign g i j (hi j)

end FairDivision.FE
