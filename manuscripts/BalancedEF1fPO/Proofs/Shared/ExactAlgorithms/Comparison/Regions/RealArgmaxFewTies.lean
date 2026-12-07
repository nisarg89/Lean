import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.RealMaximizerFewTies
import Mathlib.Data.Finset.Max

/-!
# The FE perturbation bound for actual itemwise argmax sets

This wraps the matrix obstruction in the manuscript's `argmax` notation.
The finite-maximum theorem makes each recipient set nonempty.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Agents maximizing the adjusted score of one item. -/
noncomputable def realMaximizingAgents {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (α ξ : Fin n → ℝ)
    (g : Fin m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ∀ j : Fin n,
    α j * (v j g : ℝ) - ξ j ≤ α i * (v i g : ℝ) - ξ i

theorem realMaximizingAgents_nonempty {n m : ℕ}
    (anchor : Fin n) (v : Fin n → Fin m → ℚ)
    (α ξ : Fin n → ℝ) (g : Fin m) :
    (realMaximizingAgents v α ξ g).Nonempty := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n))
    (fun j => α j * (v j g : ℝ) - ξ j)
    (⟨anchor, Finset.mem_univ anchor⟩)
  refine ⟨i, ?_⟩
  simp only [realMaximizingAgents, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun j => hi j (Finset.mem_univ j)

theorem realMaximizingAgents_tie {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (α ξ : Fin n → ℝ)
    (g : Fin m) (i j : Fin n)
    (hi : i ∈ realMaximizingAgents v α ξ g)
    (hj : j ∈ realMaximizingAgents v α ξ g) :
    α i * (v i g : ℝ) - ξ i = α j * (v j g : ℝ) - ξ j := by
  classical
  simp only [realMaximizingAgents, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi hj
  exact le_antisymm (hj i) (hi j)

/-- Generic-minor rational values leave at most `2n−2` additional
maximizing recipients for arbitrary positive real weights and potentials. -/
theorem real_argmax_extra_choices_le {n m : ℕ}
    (anchor : Fin n) (v : Fin n → Fin m → ℚ)
    (hv : RealizesGenericComparisonMinorPattern anchor v)
    (α ξ : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    (∑ g : Fin m, ((realMaximizingAgents v α ξ g).card - 1)) ≤
      2 * n - 2 := by
  apply real_supported_tie_extra_choices_le anchor v hv α ξ hα
  · intro g
    exact realMaximizingAgents_nonempty anchor v α ξ g
  · intro g i j hi hj
    exact realMaximizingAgents_tie v α ξ g i j hi hj

/-- The number of assignments supported by these itemwise argmax sets
is at most `2^(2n−2)`. -/
theorem real_argmax_supported_assignments_card_le {n m : ℕ}
    (anchor : Fin n) (v : Fin n → Fin m → ℚ)
    (hv : RealizesGenericComparisonMinorPattern anchor v)
    (α ξ : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    (supportedAssignments (realMaximizingAgents v α ξ)).card ≤
      2 ^ (2 * n - 2) := by
  apply supportedAssignments_card_le_of_sparse
  · intro g
    exact realMaximizingAgents_nonempty anchor v α ξ g
  · exact real_argmax_extra_choices_le anchor v hv α ξ hα

end FairDivision.FE
