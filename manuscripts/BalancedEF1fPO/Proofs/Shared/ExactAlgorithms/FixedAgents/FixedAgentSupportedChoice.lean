import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.SupportedAssignments
import ArithmeticPrograms.LinearProgramming.PrimalDualPair
import FairDivision.Computation.Optimization.Convexity.PotentialSpread

/-!
# Supporting recipient sets in the fixed-agent FE search

This is the mathematical coverage part of the Section 5 hyperplane
arrangement search. At every weighted-welfare maximizing balanced integral
allocation, exact dual prices certify that each assigned agent is among
those with greatest adjusted weighted value for the item. The finite
recipient sets are nonempty and therefore give an explicit finite candidate
family. Bounds on its size need the separate generic perturbation theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The adjusted weighted value used in the manuscript's arrangement. -/
def adjustedValue {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α ξ : Fin n → ℝ) (i : Fin n) (g : Fin m) : ℝ :=
  α i * v i g - ξ i

/-- The set `T_g` of tied greatest adjusted-value recipients. -/
noncomputable def supportedRecipients {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (g : Fin m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter
    (fun i => ∀ j : Fin n, adjustedValue v α ξ j g ≤ adjustedValue v α ξ i g)

/-- Every item has at least one supported recipient when an agent exists. -/
theorem supportedRecipients_nonempty {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ) (g : Fin m) :
    (supportedRecipients v α ξ g).Nonempty := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' hne (fun k => adjustedValue v α ξ k g)
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro j
  have hj := Finset.le_sup'
    (fun k => adjustedValue v α ξ k g) (Finset.mem_univ j)
  rw [hi] at hj
  exact hj

/-- A balanced integral welfare maximizer is contained in a supported
recipient family for suitable dual potentials. -/
theorem exists_supported_potentials_of_weighted_max {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (A : Allocation n m) (hA : IsBalanced A)
    (hmax : ∀ x : Fin n → Fin m → ℝ, IsBalancedFractional x →
      weightedWelfare v α x ≤ weightedWelfare v α (integralFractional A)) :
    ∃ ξ : Fin n → ℝ,
      ∃ p : Fin m → ℝ,
        DualFeasible v α ξ p ∧
        balancedDualObjective ξ p =
          weightedWelfare v α (integralFractional A) ∧
        ∀ g : Fin m, A g ∈ supportedRecipients v α ξ g := by
  obtain ⟨xopt, hxopt, hmaxopt, ξ, p, hd, hdual⟩ :=
    exists_balanced_dual_optimum hn v α
  have hAle : weightedWelfare v α (integralFractional A) ≤
      weightedWelfare v α xopt :=
    hmaxopt _ (balanced_integral_fractional A hA)
  have hxle : weightedWelfare v α xopt ≤
      weightedWelfare v α (integralFractional A) := hmax xopt hxopt
  have heq : balancedDualObjective ξ p =
      weightedWelfare v α (integralFractional A) := by
    linarith
  have htight := (complementary_slackness v α ξ p A hA hd heq).1
  refine ⟨ξ, p, hd, heq, ?_⟩
  intro g
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro j
  have hg : g ∈ bundle A (A g) := by simp [bundle]
  have hzero := htight (A g) g hg
  have hdual := hd j g
  unfold edgeSlack at hzero
  unfold adjustedValue
  linarith

/-- The maximizing allocation is one member of the finite family of
assignments supported on these recipient sets. -/
theorem weighted_max_mem_supportedAssignments {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (A : Allocation n m) (hA : IsBalanced A)
    (hmax : ∀ x : Fin n → Fin m → ℝ, IsBalancedFractional x →
      weightedWelfare v α x ≤ weightedWelfare v α (integralFractional A)) :
    ∃ ξ : Fin n → ℝ,
      A ∈ supportedAssignments (supportedRecipients v α ξ) := by
  obtain ⟨ξ, _, _, _, hmem⟩ :=
    exists_supported_potentials_of_weighted_max hn v α A hA hmax
  refine ⟨ξ, ?_⟩
  exact Fintype.mem_piFinset.mpr hmem

end FairDivision.FE
