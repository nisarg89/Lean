import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLP
import Mathlib.Tactic

/-!
# Semantic rows of the rational support-correction LP

These equations expose each finite LP row as a column quota, row quota,
forbidden-edge zero, one side of an absolute-distance bound, or the
total distance budget. They are the bridge from the solver's generic
primal certificate to the FE source allocation.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open Lax109476.LinearProgram

/-- Reindexed native value of a correction constraint. -/
def nativeRowValue {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (r : Constraint n) : ℚ :=
  (∑ i : Fin n, ∑ g : Fin n,
    zCoefficient allowed r i g * corrected x i g) +
  (∑ i : Fin n, ∑ g : Fin n,
    slackCoefficient r i g * slack x i g)

/-- The generic LP row is the structured matrix row. -/
theorem rowValue_program_eq_native {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (r : Constraint n) :
    rowValue (program allowed Y budget) x
      ((rowEquiv n) r) = nativeRowValue allowed x r := by
  classical
  unfold rowValue program nativeRowValue
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (varEquiv n)
    (fun j : Fin (Fintype.card (Variable n)) =>
      matrix allowed r ((varEquiv n).symm j) * x j)]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type,
    matrix, corrected, slack]

/-- Positive column-quota row. -/
theorem columnUpperRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (g : Fin n) :
    nativeRowValue allowed x (.inl (g, 0)) =
      ∑ i : Fin n, corrected x i g := by
  classical
  simp [nativeRowValue, zCoefficient, slackCoefficient,
    Fintype.sum_prod_type, Finset.sum_ite_eq']

/-- Negative column-quota row. -/
theorem columnLowerRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (g : Fin n) :
    nativeRowValue allowed x (.inl (g, 1)) =
      -(∑ i : Fin n, corrected x i g) := by
  classical
  simp [nativeRowValue, zCoefficient, slackCoefficient,
    Fintype.sum_prod_type, Finset.sum_ite_eq',
    Finset.sum_neg_distrib]

/-- Positive row-quota constraint. -/
theorem rowUpperRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (i : Fin n) :
    nativeRowValue allowed x (.inl (i, 2)) =
      ∑ g : Fin n, corrected x i g := by
  classical
  simp [nativeRowValue, zCoefficient, slackCoefficient,
    Fintype.sum_prod_type, Finset.sum_ite_eq']

/-- Negative row-quota constraint. -/
theorem rowLowerRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (i : Fin n) :
    nativeRowValue allowed x (.inl (i, 3)) =
      -(∑ g : Fin n, corrected x i g) := by
  classical
  simp [nativeRowValue, zCoefficient, slackCoefficient,
    Fintype.sum_prod_type, Finset.sum_ite_eq',
    Finset.sum_neg_distrib]

/-- A forbidden entry is constrained to zero; an allowed entry has a
vacuous zero row. -/
theorem supportRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (i g : Fin n) :
    nativeRowValue allowed x (.inr (.inl ((i, g), 0))) =
      if allowed i g then 0 else corrected x i g := by
  classical
  simp [nativeRowValue, zCoefficient, slackCoefficient,
    Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel,
    Finset.sum_ite_eq']

/-- First half of the absolute-error inequality. -/
theorem positiveErrorRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (i g : Fin n) :
    nativeRowValue allowed x (.inr (.inl ((i, g), 1))) =
      corrected x i g - slack x i g := by
  classical
  simp [nativeRowValue, zCoefficient, slackCoefficient,
    Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel,
    Finset.sum_ite_eq', sub_eq_add_neg]

/-- Second half of the absolute-error inequality. -/
theorem negativeErrorRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (i g : Fin n) :
    nativeRowValue allowed x (.inr (.inl ((i, g), 2))) =
      -corrected x i g - slack x i g := by
  classical
  simp [nativeRowValue, zCoefficient, slackCoefficient,
    Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel,
    Finset.sum_ite_eq', sub_eq_add_neg]

/-- The final row limits the sum of distance slacks. -/
theorem totalDistanceRow {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (x : Fin (Fintype.card (Variable n)) → ℚ) :
    nativeRowValue allowed x (.inr (.inr ())) =
      ∑ i : Fin n, ∑ g : Fin n, slack x i g := by
  classical
  simp [nativeRowValue, zCoefficient, slackCoefficient,
    Fintype.sum_prod_type]

end SupportCorrectionLP
end FairDivision.FE.Hardness
