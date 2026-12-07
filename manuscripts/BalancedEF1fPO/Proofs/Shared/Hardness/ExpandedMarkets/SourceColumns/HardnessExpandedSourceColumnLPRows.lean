import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLP
import Mathlib.Tactic

/-!
# Semantic rows of the exact source-column LP

The generic rational LP matrix has exactly the source completion
inequalities: completed columns, retention of source mass, zero outside
allowed edges, a row-surplus budget, and a per-row expenditure bound.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax109476.LinearProgram

/-- The row value in the semantic finite coordinates. -/
def nativeRowValue {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (q : Fin n → ℚ)
    (z : Fin (Fintype.card (Variable n)) → ℚ)
    (r : Constraint n) : ℚ :=
  (∑ i : Fin n, ∑ g : Fin n,
    entryCoefficient allowed q r i g * completed z i g) +
  (∑ i : Fin n,
    surplusCoefficient r i * surplus z i)

/-- Reindex the solver's row to the source-column coordinates. -/
theorem rowValue_program_eq_native {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (z : Fin (Fintype.card (Variable n)) → ℚ)
    (r : Constraint n) :
    rowValue (program allowed Y q M) z ((rowEquiv n) r) =
      nativeRowValue allowed q z r := by
  classical
  unfold rowValue program nativeRowValue
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (varEquiv n)
    (fun j : Fin (Fintype.card (Variable n)) =>
      matrix allowed q r ((varEquiv n).symm j) * z j)]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type,
    matrix, completed, surplus]

/-- Upper half of a completed-column equality. -/
theorem columnUpperRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (q : Fin n → ℚ)
    (z : Fin (Fintype.card (Variable n)) → ℚ)
    (g : Fin n) :
    nativeRowValue allowed q z (.inl (.inl (g, 0))) =
      ∑ i : Fin n, completed z i g := by
  classical
  simp [nativeRowValue, entryCoefficient,
    surplusCoefficient, Fintype.sum_prod_type,
    Finset.sum_ite_eq']

/-- Lower half of a completed-column equality. -/
theorem columnLowerRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (q : Fin n → ℚ)
    (z : Fin (Fintype.card (Variable n)) → ℚ)
    (g : Fin n) :
    nativeRowValue allowed q z (.inl (.inl (g, 1))) =
      -(∑ i : Fin n, completed z i g) := by
  classical
  simp [nativeRowValue, entryCoefficient,
    surplusCoefficient, Fintype.sum_prod_type,
    Finset.sum_ite_eq', Finset.sum_neg_distrib]

private theorem sum_entry {n : ℕ} (i g : Fin n) (f : Fin n → Fin n → ℚ) :
    (∑ x : Fin n, ∑ y : Fin n, if x = i ∧ y = g then f x y else 0) = f i g := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [Finset.sum_ite_eq']
  · intro x _ hx
    simp [hx]
  · simp

/-- Original source mass is retained entrywise. -/
theorem retainedEntryRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (q : Fin n → ℚ)
    (z : Fin (Fintype.card (Variable n)) → ℚ)
    (i g : Fin n) :
    nativeRowValue allowed q z
      (.inl (.inr ((i, g), 0))) =
      -completed z i g := by
  classical
  simp [nativeRowValue, entryCoefficient, surplusCoefficient]
  exact sum_entry i g (fun x y => -completed z x y)

/-- A forbidden source edge is forced to zero. -/
theorem supportRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (q : Fin n → ℚ)
    (z : Fin (Fintype.card (Variable n)) → ℚ)
    (i g : Fin n) :
    nativeRowValue allowed q z
      (.inl (.inr ((i, g), 1))) =
      if allowed i g then 0 else completed z i g := by
  classical
  simp [nativeRowValue, entryCoefficient, surplusCoefficient]
  exact sum_entry i g (fun x y => if allowed i g then 0 else completed z x y)

/-- A row-surplus slack dominates the excess row mass. -/
theorem rowSurplusRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (q : Fin n → ℚ)
    (z : Fin (Fintype.card (Variable n)) → ℚ)
    (i : Fin n) :
    nativeRowValue allowed q z
      (.inr (.inl (i, 0))) =
      (∑ g : Fin n, completed z i g) -
        surplus z i := by
  classical
  simp [nativeRowValue, entryCoefficient,
    surplusCoefficient, Finset.sum_ite_eq', sub_eq_add_neg]

/-- Each row's new expenditure stays within the manuscript's
matched-column deficit budget. -/
theorem priceRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (q : Fin n → ℚ)
    (z : Fin (Fintype.card (Variable n)) → ℚ)
    (i : Fin n) :
    nativeRowValue allowed q z
      (.inr (.inl (i, 1))) =
      ∑ g : Fin n, q g * completed z i g := by
  classical
  simp [nativeRowValue, entryCoefficient,
    surplusCoefficient, Fintype.sum_prod_type,
    Finset.sum_ite_eq']

/-- The final row controls total row surplus. -/
theorem totalSurplusRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (q : Fin n → ℚ)
    (z : Fin (Fintype.card (Variable n)) → ℚ) :
    nativeRowValue allowed q z (.inr (.inr ())) =
      ∑ i : Fin n, surplus z i := by
  classical
  simp [nativeRowValue, entryCoefficient,
    surplusCoefficient, Fintype.sum_prod_type]

end SourceColumnLP
end FairDivision.FE.Hardness
