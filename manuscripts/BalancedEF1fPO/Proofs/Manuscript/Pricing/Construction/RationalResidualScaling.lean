import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScaling
import FairDivision.Computation.Optimization.Prices.FairnessResidual
import Mathlib.Algebra.Order.GroupWithZero.OrderIso

/-!
# Positive scaling of the capped fairness residual

The manuscript clears one common positive denominator before applying its
integer residual argument. Its private zero comparison items are preserved
by positive scaling, so the capped residual scales exactly.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

private theorem finiteInf_mul_pos {m : ℕ}
    (c : ℝ) (hc : 0 < c) (X : Finset (Fin m)) (hX : X.Nonempty)
    (u : Fin m → ℝ) :
    X.inf' hX (fun g => c * u g) = c * X.inf' hX u := by
  symm
  exact Finset.apply_inf'_eq_inf'_comp _ (fun z : ℝ => c * z)
    (by intro x y; exact mul_min_of_nonneg x y hc.le)

private theorem finiteSup_mul_pos {m : ℕ}
    (c : ℝ) (hc : 0 < c) (X : Finset (Fin m)) (hX : X.Nonempty)
    (u : Fin m → ℝ) :
    X.sup' hX (fun g => c * u g) = c * X.sup' hX u := by
  symm
  exact Finset.apply_sup'_eq_sup'_comp _ (fun z : ℝ => c * z)
    (by intro x y; exact mul_max_of_nonneg x y hc.le)

private theorem comparisonMin_mul_pos {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (c : ℝ) (hc : 0 < c) (u : Fin m → ℝ)
    (A : BalancedAllocation n m) (i : Fin n) :
    comparisonMin hn hmn (fun g => c * u g) A i =
      c * comparisonMin hn hmn u A i := by
  unfold comparisonMin
  dsimp
  split_ifs with h
  · rw [mul_min_of_nonneg _ _ hc.le, mul_zero]
    congr 1
    exact finiteInf_mul_pos c hc _ _ u
  · exact finiteInf_mul_pos c hc _ _ u

private theorem comparisonMax_mul_pos {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (c : ℝ) (hc : 0 < c) (u : Fin m → ℝ)
    (A : BalancedAllocation n m) (i : Fin n) :
    comparisonMax hn hmn (fun g => c * u g) A i =
      c * comparisonMax hn hmn u A i := by
  unfold comparisonMax
  dsimp
  split_ifs with h
  · rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
    congr 1
    exact finiteSup_mul_pos c hc _ _ u
  · exact finiteSup_mul_pos c hc _ _ u

private theorem rawEnvy_mul_pos {n m : ℕ}
    (c : ℝ) (v : Fin n → Fin m → ℝ)
    (A : Allocation n m) (i j : Fin n) :
    rawEnvy (fun a g => c * v a g) A i j =
      c * rawEnvy v A i j := by
  simp [rawEnvy, additiveValue, Finset.mul_sum, mul_sub]

/-- Multiplying every singleton value by the same positive scalar multiplies
all capped fairness residuals by that scalar, including the private-zero
short-bundle convention. -/
theorem fairnessResidual_mul_pos {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (c : ℝ) (hc : 0 < c) (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (i j : Fin n) :
    fairnessResidual hn hmn (fun a g => c * v a g) A i j =
      c * fairnessResidual hn hmn v A i j := by
  unfold fairnessResidual
  rw [rawEnvy_mul_pos,
    comparisonMin_mul_pos hn hmn c hc (v i) A i,
    comparisonMax_mul_pos hn hmn c hc (v i) A j]
  rw [mul_min_of_nonneg _ _ hc.le]
  congr 1
  ring

/-- The integerized input residual is the common positive denominator times
the original rational-input residual. -/
theorem rationalTableNum_fairnessResidual {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (A : BalancedAllocation n m) (i j : Fin n) :
    fairnessResidual hn hmn
        (fun a g => (rationalTableNum v a g : ℝ)) A i j =
      (rationalTableDen v : ℝ) *
        fairnessResidual hn hmn (fun a g => (v a g : ℝ)) A i j := by
  have hD : (0 : ℝ) < rationalTableDen v := by
    exact_mod_cast rationalTableDen_pos v
  have htable :
      (fun a g => (rationalTableNum v a g : ℝ)) =
        (fun a g => (rationalTableDen v : ℝ) * (v a g : ℝ)) := by
    funext a g
    exact rationalTableNum_real_eq v a g
  rw [htable]
  exact fairnessResidual_mul_pos hn hmn _ hD _ A i j

end FairDivision.FE
