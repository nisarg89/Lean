import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceMatrix
import FairDivision.Definitions

/-!
# Integral utility vectors for the utility-space Pareto LP

Every integral allocation produces an integer utility vector. An itemwise
integer value bound `V` makes each coordinate at most `mV` in absolute
value, giving the matrix coefficient bound in the manuscript's LP.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Integer utility of an agent's bundle in an integral allocation. -/
def integerUtility {n m : ℕ}
    (v : Fin n → Fin m → ℤ) (A : Allocation n m) (i : Fin n) : ℤ :=
  ∑ g ∈ bundle A i, v i g

/-- Casting the integer utility vector agrees with the ordinary real
additive utility of the same bundle. -/
theorem integerUtility_cast_real {n m : ℕ}
    (v : Fin n → Fin m → ℤ) (A : Allocation n m) (i : Fin n) :
    (integerUtility v A i : ℝ) =
      additiveValue (fun a g => (v a g : ℝ)) i (bundle A i) := by
  simp [integerUtility, additiveValue]

/-- An itemwise value bound gives the manuscript's `mV` utility bound. -/
theorem integerUtility_abs_le {n m : ℕ}
    (v : Fin n → Fin m → ℤ) (V : ℕ)
    (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (A : Allocation n m) (i : Fin n) :
    |integerUtility v A i| ≤ ((m * V : ℕ) : ℤ) := by
  let X := bundle A i
  have hcard : X.card ≤ m := by
    simpa [X] using Finset.card_le_univ X
  have hcardInt : (X.card : ℤ) ≤ (m : ℤ) := by exact_mod_cast hcard
  calc
    |integerUtility v A i| = |∑ g ∈ X, v i g| := rfl
    _ ≤ ∑ g ∈ X, |v i g| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ X, (V : ℤ) := by
      apply Finset.sum_le_sum
      intro g _
      exact hv i g
    _ = (X.card : ℤ) * (V : ℤ) := by simp
    _ ≤ (m : ℤ) * (V : ℤ) :=
      mul_le_mul_of_nonneg_right hcardInt (by exact_mod_cast Nat.zero_le V)
    _ = ((m * V : ℕ) : ℤ) := by norm_cast

/-- The explicit utility-space matrix for any finite family of integral
allocations has coefficients bounded by `2mV+1`. -/
theorem integerAllocationUtilityMatrix_entry_abs_le
    {n m c : ℕ} (v : Fin n → Fin m → ℤ) (V : ℕ)
    (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (family : Fin c → Allocation n m) (A : Allocation n m)
    (row : Fin (n + 1)) (col : Fin (c + n)) :
    |utilitySpaceMatrix
      (fun j i => integerUtility v (family j) i)
      (integerUtility v A) row col| ≤
      ((2 * (m * V) + 1 : ℕ) : ℤ) := by
  exact utilitySpaceMatrix_entry_abs_le
    (fun j i => integerUtility v (family j) i)
    (integerUtility v A) (m * V)
    (fun j i => integerUtility_abs_le v V hv (family j) i)
    (integerUtility_abs_le v V hv A) row col

end FairDivision.FE
