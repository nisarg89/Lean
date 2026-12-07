import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMinimalPrice
import Mathlib.Tactic

/-!
# Exact dual rows of the rational common-gain LP

The solver dual is unpacked into rational welfare weights, row
potentials, and good prices. The two split gain columns force the
weights to sum to one; each allocation column gives the supporting
price inequality.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax109476.LinearProgram Lax109476.RationalCertificates

/-- A generic exact solver dual column in structured row coordinates. -/
theorem columnValue_program_eq {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ)
    (v : CommonLPVar A) :
    columnValue (program w x) dual ((varEquiv A) v) =
      ∑ r : CommonLPRow A,
        coefficient w r v * dual ((rowEquiv A) r) := by
  classical
  unfold columnValue program
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (rowEquiv A)
    (fun j : Fin (Fintype.card (CommonLPRow A)) =>
      coefficient w ((rowEquiv A).symm j) v * dual j)]
  simp

/-- The rational allocation-column equation of the common dual. -/
theorem dual_entry_eq {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ)
    (i g : Fin A) :
    columnValue (program w x) dual
      ((varEquiv A) (.inl (i, g))) =
      potential dual i + price dual g - weight dual i * w i g := by
  rw [columnValue_program_eq]
  simp [coefficient, Fintype.sum_sum_type,
    potential, price, weight]
  ring

/-- The positive gain column forces total dual weight at least one. -/
theorem dual_gainPlus_eq {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ) :
    columnValue (program w x) dual
      ((varEquiv A) (.inr true)) =
      ∑ i : Fin A, weight dual i := by
  rw [columnValue_program_eq]
  simp [coefficient, Fintype.sum_sum_type, weight]

/-- The negative gain column forces total dual weight at most one. -/
theorem dual_gainMinus_eq {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ) :
    columnValue (program w x) dual
      ((varEquiv A) (.inr false)) =
      -(∑ i : Fin A, weight dual i) := by
  rw [columnValue_program_eq]
  simp [coefficient, Fintype.sum_sum_type,
    Finset.sum_neg_distrib, weight]

/-- An exact rational dual feasibility certificate gives the paper's
nonnegative normalized weights and price-support inequalities. -/
theorem dual_feasible_support {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ)
    (hd : DualFeasible (program w x) dual) :
    (∀ i, 0 ≤ weight dual i) ∧
      (∑ i : Fin A, weight dual i) = 1 ∧
      (∀ i, 0 ≤ potential dual i) ∧
      (∀ g, 0 ≤ price dual g) ∧
      (∀ i g, weight dual i * w i g ≤
        potential dual i + price dual g) := by
  have hα : ∀ i, 0 ≤ weight dual i := by
    intro i
    exact hd.1 ((rowEquiv A) (.inr i))
  have hξ : ∀ i, 0 ≤ potential dual i := by
    intro i
    exact hd.1 ((rowEquiv A) (.inl (.inl i)))
  have hp : ∀ g, 0 ≤ price dual g := by
    intro g
    exact hd.1 ((rowEquiv A) (.inl (.inr g)))
  have hplus := hd.2 ((varEquiv A) (.inr true))
  have hminus := hd.2 ((varEquiv A) (.inr false))
  rw [dual_gainPlus_eq] at hplus
  rw [dual_gainMinus_eq] at hminus
  have hsum : (∑ i : Fin A, weight dual i) = 1 := by
    simp only [program, Equiv.symm_apply_apply, objective] at hplus hminus
    linarith
  have hsupport : ∀ i g,
      weight dual i * w i g ≤
        potential dual i + price dual g := by
    intro i g
    have h := hd.2 ((varEquiv A) (.inl (i, g)))
    rw [dual_entry_eq] at h
    simp only [program, Equiv.symm_apply_apply, objective] at h
    linarith
  exact ⟨hα, hsum, hξ, hp, hsupport⟩

end RationalCommonLP
end FairDivision.FE.Hardness
