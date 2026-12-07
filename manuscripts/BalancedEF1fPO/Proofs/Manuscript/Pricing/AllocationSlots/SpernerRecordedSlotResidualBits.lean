import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotQueryInputHeight
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalResidualScaling
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.StandardForm.IntegerFairnessResidualBits
import ArithmeticPrograms.Rational.RationalGridOutputBits

/-!
# Input-height bound for fixed-allocation rational fairness residuals

A fixed signed-slot assignment determines a balanced allocation. The
manuscript's capped fairness residual is then a rational constant in every
closed query region. The compiled real scaling theorem and integer-residual
size bound imply that this constant has polynomial canonical bit length in
the valuation-table input, independently of the query weight and continuous
QP/flow witnesses.

The scaling and canonical bit-height theorems in this module have been checked by Lean. No runtime claim.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Clearing the valuation table's common positive denominator also clears
its capped rational residual, including the private-zero comparison cases. -/
theorem rationalFairnessResidual_eq_integer_div_tableDen {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (A : BalancedAllocation n m) (i j : Fin n) :
    rationalFairnessResidual hn hmn v A i j =
      (integerFairnessResidual hn hmn (rationalTableNum v) A i j : ℚ) /
        (rationalTableDen v : ℚ) := by
  have hreal :
      (integerFairnessResidual hn hmn
          (rationalTableNum v) A i j : ℝ) =
        (rationalTableDen v : ℝ) *
          (rationalFairnessResidual hn hmn v A i j : ℝ) := by
    calc
      (integerFairnessResidual hn hmn
          (rationalTableNum v) A i j : ℝ) =
          fairnessResidual hn hmn
            (fun a g => (rationalTableNum v a g : ℝ)) A i j :=
        integerFairnessResidual_cast hn hmn (rationalTableNum v) A i j
      _ = (rationalTableDen v : ℝ) *
            fairnessResidual hn hmn
              (fun a g => (v a g : ℝ)) A i j :=
        rationalTableNum_fairnessResidual hn hmn v A i j
      _ = (rationalTableDen v : ℝ) *
            (rationalFairnessResidual hn hmn v A i j : ℝ) := by
        rw [rationalFairnessResidual_cast hn hmn v A i j]
  have hrat :
      (integerFairnessResidual hn hmn
          (rationalTableNum v) A i j : ℚ) =
        (rationalTableDen v : ℚ) *
          rationalFairnessResidual hn hmn v A i j := by
    exact_mod_cast hreal
  have hD : (rationalTableDen v : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (rationalTableDen_pos v))
  apply (eq_div_iff hD).2
  simpa only [mul_comm] using hrat.symm

/-- Canonical rational numerator-plus-denominator length of each fixed
capped residual. The bound is polynomial in the table dimensions and input
bit length and does not depend on the query weight or the discrete slotting. -/
theorem sparseRatBits_rationalFairnessResidual_le_inputBits {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (A : BalancedAllocation n m) (i j : Fin n) :
    sparseRatBits (rationalFairnessResidual hn hmn v A i j) ≤
      Nat.size (2 * m + 2) + 2 + 3 * rationalTableInputBits v := by
  let q := rationalFairnessResidual hn hmn v A i j
  let z := integerFairnessResidual hn hmn (rationalTableNum v) A i j
  let D := rationalTableDen v
  have hraw : sparseRatBits q ≤ Nat.size z.natAbs + Nat.size D := by
    exact rational_num_den_size_le_raw q z D
      (rationalTableDen_pos v)
      (rationalFairnessResidual_eq_integer_div_tableDen hn hmn v A i j)
  have hz := integerFairnessResidual_rationalTableNum_bits_le_inputBits
    hn hmn v A i j
  have hD := natSize_rationalTableDen_le_inputBits v
  unfold sparseRatBits at hraw ⊢
  dsimp only [q, z, D] at hraw
  omega

end FairDivision.FE
