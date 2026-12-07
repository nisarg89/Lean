import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentExactHardness
import Complexitylib.Classes.P.Unary
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Rat.Floor

/-!
# Exact native copy count for the source construction's linear polynomial

The active normalized-source construction chooses f = X + C c for one fixed
nonnegative rational c before all input dimensions. This file does not claim
that an arbitrary source polynomial has this form. It implements the literal
Q = ceil(4n/delta) using only natural multiplication, addition, truncated
subtraction and division by the fixed denominator of c. Existing UnaryFn
closure theorems therefore supply the actual unary count needed by both
replication loops.
-/

set_option autoImplicit false

namespace FEBlueprint.CurrentExactHardness.CopyCount

open Complexity

/-- Compatibility between the two existing ceiling interfaces. This follows
from their Galois characterizations, without a new division algorithm. -/
private theorem natCeil_nat_quotient (a d : ℕ) (hd : 0 < d) :
    ⌈(a : ℚ) / (d : ℚ)⌉₊ = (a + d - 1) / d := by
  rw [← Nat.ceilDiv_eq_add_pred_div]
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hdQ).mpr
    have hBound : a ≤ d * (a ⌈/⌉ d) :=
      (ceilDiv_le_iff_le_mul hd).mp le_rfl
    exact_mod_cast (by simpa only [Nat.mul_comm] using hBound : a ≤ (a ⌈/⌉ d) * d)
  · apply (ceilDiv_le_iff_le_mul hd).mpr
    have hBound := (div_le_iff₀ hdQ).mp (Nat.le_ceil ((a : ℚ) / d))
    have hCast : (a : ℚ) ≤ (d : ℚ) * (⌈(a : ℚ) / d⌉₊ : ℚ) := by
      simpa only [mul_comm] using hBound
    exact_mod_cast hCast

/-- The fixed numerator and denominator of c are constants of this program. -/
def linearCount (c : ℚ) (n : ℕ) : ℕ :=
  (4 * n * n * c.den + 4 * n * c.num.natAbs + c.den - 1) / c.den

/-- This is exactly the parent construction's ceiling, not a larger
convenient copy count. It also includes n=0 and c=0. -/
theorem copies_linear_eq (c : ℚ) (hc : 0 ≤ c) (n : ℕ) :
    copies (Polynomial.X + Polynomial.C c) n = linearCount c n := by
  have hAbs : (c.num.natAbs : ℚ) = (c.num : ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ))
        (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hc))
  have hValue : (c.num.natAbs : ℚ) / (c.den : ℚ) = c := by
    rw [hAbs]
    exact c.num_div_den
  have hDen : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  have hExpression :
      4 * (n : ℚ) * ((n : ℚ) + c) =
        ((4 * n * n * c.den + 4 * n * c.num.natAbs : ℕ) : ℚ) / c.den := by
    calc
      4 * (n : ℚ) * ((n : ℚ) + c) =
          4 * (n : ℚ) * ((n : ℚ) + (c.num.natAbs : ℚ) / c.den) :=
        congrArg (fun r : ℚ => 4 * (n : ℚ) * ((n : ℚ) + r)) hValue.symm
      _ = _ := by
        push_cast
        field_simp [hDen] <;> ring
  unfold copies delta
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, div_inv_eq_mul]
  rw [hExpression]
  exact natCeil_nat_quotient _ _ c.den_pos

/-- The same explicit natural arithmetic is FP in unary for every unary
input dimension. No unrestricted rational-arithmetic runtime is assumed. -/
theorem linearCount_unary (c : ℚ) {n : List Bool → ℕ} (hn : UnaryFn n) :
    UnaryFn (fun input => linearCount c (n input)) := by
  have hFourN := (UnaryFn.const 4).mul hn
  exact (((((hFourN.mul hn).mul (UnaryFn.const c.den)).add
    (hFourN.mul (UnaryFn.const c.num.natAbs))).add
      (UnaryFn.const c.den)).sub (UnaryFn.const 1)).div (UnaryFn.const c.den)

/-- Discharges the exact copy-loop arithmetic child when the fixed source
polynomial has the form actually selected by the tolerance construction. -/
theorem copies_linear_unary (c : ℚ) (hc : 0 ≤ c) {n : List Bool → ℕ}
    (hn : UnaryFn n) :
    UnaryFn (fun input => copies (Polynomial.X + Polynomial.C c) (n input)) :=
  (linearCount_unary c hn).of_eq (fun input => (copies_linear_eq c hc (n input)).symm)

end FEBlueprint.CurrentExactHardness.CopyCount

#print axioms FEBlueprint.CurrentExactHardness.CopyCount.copies_linear_eq
#print axioms FEBlueprint.CurrentExactHardness.CopyCount.copies_linear_unary
