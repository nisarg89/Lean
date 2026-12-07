import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPRowValueByKind
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPRhsNumeric
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTConcreteQueryHeight
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryWords
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Tactic

/-!
# Uniform rational heights for costed FE mask operands

The row selector uses at most two approximate QP coordinates. The
upper RHS selector uses the existing concrete FE KKT component-height
bound. A single polynomial envelope therefore covers both operands of
the exact slack addition, independently of the selected row family.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPConcreteMaskOperandHeight

open FairDivision.FE
open Lax109476Proofs.RationalArithmeticBounds

def operandCap (H X : ℕ) : ℕ :=
  2 * (X + 4 * H ^ 6) ^ 2

private theorem positive_height (x : ℚ) (X : ℕ)
    (hX : 1 ≤ X) (hx : Height x X) :
    Height (max x 0) X := by
  by_cases h : x ≤ 0
  · rw [max_eq_right h]
    exact height_mono 0 height_zero hX
  · have h0 : 0 ≤ x := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left h0]
    exact hx

private theorem typed_row_height {n m : ℕ}
    (x : SpernerRationalQPPoint n m)
    (X : ℕ) (hX : 1 ≤ X)
    (hxi : ∀ i, Height (x.xi i) X)
    (hp : ∀ g, Height (x.price g) X)
    (row : SpernerQPRow n m) :
    Height (spernerQPRowValue row (spernerQPPositivePart x))
      (2 * X ^ 2) := by
  have hmono : X ≤ 2 * X ^ 2 := by nlinarith
  cases row with
  | dual i g =>
      simpa [spernerQPRowValue, spernerQPPositivePart,
        pow_two, mul_assoc] using
        height_add (x.xi i) (x.price g) X X (hxi i) (hp g)
  | xiLower i =>
      simpa [spernerQPRowValue, spernerQPPositivePart] using
        height_mono _ (hxi i) hmono
  | xiUpper i =>
      simpa [spernerQPRowValue, spernerQPPositivePart] using
        height_mono _ (height_neg _ X (hxi i)) hmono
  | priceLower g =>
      simpa [spernerQPRowValue, spernerQPPositivePart] using
        height_mono _ (hp g) hmono
  | priceUpper g =>
      simpa [spernerQPRowValue, spernerQPPositivePart] using
        height_mono _ (height_neg _ X (hp g)) hmono
  | positiveLower i =>
      simpa [spernerQPRowValue, spernerQPPositivePart] using
        height_mono _ (positive_height (x.xi i) X hX (hxi i)) hmono
  | positiveUpper i =>
      simpa [spernerQPRowValue, spernerQPPositivePart] using
        height_mono _
          (height_neg _ X
            (positive_height (x.xi i) X hX (hxi i))) hmono
  | positiveAboveXi i =>
      simpa [spernerQPRowValue, spernerQPPositivePart,
        pow_two, mul_assoc] using
        height_sub (max (x.xi i) 0) (x.xi i) X X
          (positive_height (x.xi i) X hX (hxi i)) (hxi i)

private theorem cap_bounds (H X : ℕ)
    (hH : 1 ≤ H) (hX : 1 ≤ X) :
    2 * X ^ 2 ≤ operandCap H X ∧
      4 * H ^ 6 ≤ operandCap H X := by
  constructor
  · unfold operandCap
    exact Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left (by omega : X ≤ X + 4 * H ^ 6) 2)
  · have hsum : X + 4 * H ^ 6 ≤ (X + 4 * H ^ 6) ^ 2 :=
      Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (X + 4 * H ^ 6)
    unfold operandCap
    omega

/-- Literal row value at the canonical positive-part point. -/
theorem row_value_height (q : SpernerQPPaddedKKTQuery)
    (H X : ℕ) (hH : 1 ≤ H) (hX : 1 ≤ X)
    (hxi : ∀ i, Height (q.x.xi i) X)
    (hp : ∀ g, Height (q.x.price g) X)
    (i : Fin (spernerQPRowCount q.n q.m)) :
    Height
      (spernerQPRowValueByKind q.x
        (SpernerQPBaseRowKindRAM.baseKind q.n q.m i.val)
        (SpernerQPBaseRowKindRAM.baseLocal q.n q.m i.val))
      (operandCap H X) := by
  let row := (spernerQPRowFinEquiv q.n q.m).symm i
  have hrow := typed_row_height q.x X hX hxi hp row
  have hcode : ((spernerQPRowFinEquiv q.n q.m) row).val = i.val := by
    simp [row]
  have hvalue := spernerQPRowValueByKind_correct q.x row
  rw [hcode] at hvalue
  rw [hvalue]
  exact height_mono _ hrow (cap_bounds H X hH hX).1

/-- Literal upper RHS of every numbered FE row. -/
theorem upper_rhs_height (q : SpernerQPPaddedKKTQuery)
    (H X : ℕ) (hH : 1 ≤ H) (hX : 1 ≤ X)
    (hn : q.n ≤ H) (hm : q.m ≤ H)
    (hv : ∀ i g, Height (q.v i g) H)
    (hρ : Height q.rho H) (hM₀ : Height q.M₀ H)
    (hlam : Height q.lam H)
    (hw : ∀ i, Height (q.w i) H)
    (i : Fin (spernerQPRowCount q.n q.m)) :
    Height
      (spernerQPBaseUpperRhsNumeric
        q.v q.rho q.M₀ q.w i.val)
      (operandCap H X) := by
  let row := (spernerQPRowFinEquiv q.n q.m).symm i
  obtain ⟨_, _, _, hRows⟩ :=
    spernerQPConcrete_components_height
      q.v q.rho q.M₀ q.lam q.w H
      hn hm hv hρ hM₀ hlam hw
  have hcode : ((spernerQPRowFinEquiv q.n q.m) row).val = i.val := by
    simp [row]
  have hvalue := spernerQPBaseUpperRhsNumeric_correct
    q.v q.rho q.M₀ q.w row
  rw [hcode] at hvalue
  rw [hvalue]
  exact height_mono _
    (height_neg _ (4 * H ^ 6) (hRows row))
    (cap_bounds H X hH hX).2

end FairDivision.FE.SpernerQPConcreteMaskOperandHeight
