import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLP
import Mathlib.Tactic

/-!
# Real interpretation of the exact rational common-gain LP

The rational solver program has precisely the sign-reversed rows and
objective of the manuscript's finite standard-form common-gain LP.
This reindexing lets the already developed real duality and bounds
certify the exact rational solver's outcome.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax109476.LinearProgram Lax109476.RationalCertificates

/-- Coefficients of the rational maximization LP are the negatives of
the paper's real minimization LP after casting. -/
theorem coefficient_cast {A : ℕ}
    (w : Fin A → Fin A → ℚ)
    (r : CommonLPRow A) (v : CommonLPVar A) :
    (coefficient w r v : ℝ) =
      -commonLP_A (fun i g => (w i g : ℝ)) r v := by
  cases r with
  | inl row =>
      cases row with
      | inl i =>
          cases v with
          | inl ig =>
              by_cases h : i = ig.1 <;> simp [coefficient, commonLP_A, h]
          | inr flag => simp [coefficient, commonLP_A]
      | inr g =>
          cases v with
          | inl ig =>
              by_cases h : g = ig.2 <;> simp [coefficient, commonLP_A, h]
          | inr flag => simp [coefficient, commonLP_A]
  | inr i =>
      cases v with
      | inl ig =>
          rcases ig with ⟨j, g⟩
          by_cases h : i = j <;>
            simp [coefficient, commonLP_A, h]
      | inr flag =>
          cases flag <;>
            simp [coefficient, commonLP_A]

/-- Rational baseline utility is the real cross-value after casting. -/
theorem ownUtility_cast {A : ℕ}
    (w x : Fin A → Fin A → ℚ) (i : Fin A) :
    (ownUtility w x i : ℝ) =
      crossValue
        (fun a g => (w a g : ℝ))
        (fun a g => (x a g : ℝ)) i i := by
  simp [ownUtility, crossValue, Rat.cast_sum, Rat.cast_mul, mul_comm]

theorem bound_cast {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (r : CommonLPRow A) :
    (bound w x r : ℝ) =
      -commonLP_b
        (fun i g => (w i g : ℝ))
        (fun i g => (x i g : ℝ)) r := by
  cases r with
  | inl row => simp [bound, commonLP_b]
  | inr i => simp [bound, commonLP_b, ownUtility_cast]

theorem objective_cast {A : ℕ}
    (v : CommonLPVar A) :
    (objective v : ℝ) = -commonLP_c v := by
  cases v with
  | inl _ => simp [objective, commonLP_c]
  | inr flag => cases flag <;> simp [objective, commonLP_c]

/-- Read a solver vector in the common LP's structured coordinates. -/
noncomputable def structuredVector {A : ℕ}
    (z : Fin (Fintype.card (CommonLPVar A)) → ℝ) :
    CommonLPVar A → ℝ := fun v => z ((varEquiv A) v)

/-- One exact LP row is the negative manuscript standard-form row. -/
theorem rowValue_toReal_eq {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (z : Fin (Fintype.card (CommonLPVar A)) → ℝ)
    (r : CommonLPRow A) :
    rowValue (toReal (program w x)) z ((rowEquiv A) r) =
      -(∑ v : CommonLPVar A,
        commonLP_A (fun i g => (w i g : ℝ)) r v *
          structuredVector z v) := by
  classical
  unfold rowValue toReal program structuredVector
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (varEquiv A)
    (fun j : Fin (Fintype.card (CommonLPVar A)) =>
      (coefficient w r ((varEquiv A).symm j) : ℝ) * z j)]
  simp_rw [coefficient_cast, Equiv.symm_apply_apply, neg_mul]
  rw [Finset.sum_neg_distrib]

/-- The exact program objective is the common gain. -/
theorem primalValue_toReal_eq {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (z : Fin (Fintype.card (CommonLPVar A)) → ℝ) :
    primalValue (toReal (program w x)) z =
      commonLPGain (structuredVector z) := by
  classical
  unfold primalValue toReal program structuredVector
  rw [← Equiv.sum_comp (varEquiv A)
    (fun j : Fin (Fintype.card (CommonLPVar A)) =>
      (objective ((varEquiv A).symm j) : ℝ) * z j)]
  simp_rw [objective_cast, Equiv.symm_apply_apply, neg_mul]
  rw [Finset.sum_neg_distrib]
  change -(∑ v : CommonLPVar A,
    commonLP_c v * structuredVector z v) = commonLPGain (structuredVector z)
  rw [commonLP_cost_eq, neg_neg]

end RationalCommonLP
end FairDivision.FE.Hardness
