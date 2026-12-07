import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPRowNumericDecode
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPVarNumericDecode
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualRowDivMod
import Mathlib.Tactic

/-!
# Numeric formula for one FE primal-constraint coefficient

This formula uses only bounded natural comparisons, subtraction, quotient,
remainder, and equality. It is the value contract for the fixed IMP+
coefficient selector. Its eight row branches follow the manuscript's QP
inequality order; its three coordinate blocks follow the query arrays.


-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE

def baseDelta (a b : ℕ) : ℚ := if a = b then 1 else 0

/-- The literal coefficient of row `r` and coordinate `c`. -/
def spernerQPBaseCoefficientNumeric (n m r c : ℕ) : ℚ :=
  if r < n * m then
    if c < n then baseDelta c (r / m)
    else if c < n + m then baseDelta (c - n) (r % m)
    else 0
  else if r < n * m + n then
    baseDelta c (r - n * m)
  else if r < n * m + 2 * n then
    -baseDelta c (r - (n * m + n))
  else if r < n * m + 2 * n + m then
    baseDelta c (n + (r - (n * m + 2 * n)))
  else if r < n * m + 2 * n + 2 * m then
    -baseDelta c (n + (r - (n * m + 2 * n + m)))
  else if r < n * m + 3 * n + 2 * m then
    baseDelta c (n + m + (r - (n * m + 2 * n + 2 * m)))
  else if r < n * m + 4 * n + 2 * m then
    -baseDelta c (n + m + (r - (n * m + 3 * n + 2 * m)))
  else
    baseDelta c (n + m + (r - (n * m + 4 * n + 2 * m))) -
      baseDelta c (r - (n * m + 4 * n + 2 * m))

/-- Numeric and constructor-based FE matrix coefficients agree. -/
theorem spernerQPBaseCoefficientNumeric_correct {n m : ℕ}
    (row : SpernerQPRow n m) (col : SpernerQPVar n m) :
    spernerQPBaseCoefficientNumeric n m
        ((spernerQPRowFinEquiv n m) row).val
        ((spernerQPVarFinEquiv n m) col).val =
      spernerQPRowCoefficient row col := by
  have hRow : ((spernerQPRowFinEquiv n m) row).val=
      (match row with
      | .dual i g => g.val+m*i.val
      | .xiLower i => n*m+i.val
      | .xiUpper i => n*m+n+i.val
      | .priceLower g => n*m+2*n+g.val
      | .priceUpper g => n*m+2*n+m+g.val
      | .positiveLower i => n*m+2*n+2*m+i.val
      | .positiveUpper i => n*m+3*n+2*m+i.val
      | .positiveAboveXi i => n*m+4*n+2*m+i.val) := by
    cases row with
    | dual i g => exact spernerQPRow_dual_index i g
    | xiLower i => exact spernerQPRow_xiLower_index i
    | xiUpper i => exact spernerQPRow_xiUpper_index i
    | priceLower g => exact spernerQPRow_priceLower_index g
    | priceUpper g => exact spernerQPRow_priceUpper_index g
    | positiveLower i => exact spernerQPRow_positiveLower_index i
    | positiveUpper i => exact spernerQPRow_positiveUpper_index i
    | positiveAboveXi i => exact spernerQPRow_positiveAboveXi_index i
  have hCol : ((spernerQPVarFinEquiv n m) col).val=
      (match col with
      | .xi i => i.val
      | .price g => n+g.val
      | .positiveXi i => n+m+i.val) := by
    cases col with
    | xi i => exact spernerQPVar_xi_index i
    | price g => exact spernerQPVar_price_index g
    | positiveXi i => exact spernerQPVar_positiveXi_index i
  have hRectangle (i : Fin n) (g : Fin m) : g.val+m*i.val<n*m :=
    (finProdFinEquiv (i,g)).isLt
  -- Discharge the eight row guards before considering a coordinate block.
  -- In particular the 24 final scalar goals never contain the full selector.
  have hNumeric (j : ℕ) :
      spernerQPBaseCoefficientNumeric n m ((spernerQPRowFinEquiv n m) row).val j=
      (match row with
      | .dual i g => if j<n then baseDelta j i.val
          else if j<n+m then baseDelta (j-n) g.val else 0
      | .xiLower i => baseDelta j i.val
      | .xiUpper i => -baseDelta j i.val
      | .priceLower g => baseDelta j (n+g.val)
      | .priceUpper g => -baseDelta j (n+g.val)
      | .positiveLower i => baseDelta j (n+m+i.val)
      | .positiveUpper i => -baseDelta j (n+m+i.val)
      | .positiveAboveXi i => baseDelta j (n+m+i.val)-baseDelta j i.val) := by
    cases row with
    | dual i g =>
        rw [hRow]
        simp (disch:=omega) only [spernerQPBaseCoefficientNumeric,if_pos,if_neg,
          hRectangle,ite_true,spernerQP_dual_row_quotient,spernerQP_dual_row_remainder]
    | xiLower i =>
        have hBound := i.isLt
        rw [hRow]
        simp (disch:=omega) only [spernerQPBaseCoefficientNumeric,if_pos,if_neg,
          Nat.add_sub_cancel_left]
    | xiUpper i =>
        have hBound := i.isLt
        rw [hRow]
        simp (disch:=omega) only [spernerQPBaseCoefficientNumeric,if_pos,if_neg,
          Nat.add_sub_cancel_left]
    | priceLower g =>
        have hBound := g.isLt
        rw [hRow]
        simp (disch:=omega) only [spernerQPBaseCoefficientNumeric,if_pos,if_neg,
          Nat.add_sub_cancel_left]
    | priceUpper g =>
        have hBound := g.isLt
        rw [hRow]
        simp (disch:=omega) only [spernerQPBaseCoefficientNumeric,if_pos,if_neg,
          Nat.add_sub_cancel_left]
    | positiveLower i =>
        have hBound := i.isLt
        rw [hRow]
        simp (disch:=omega) only [spernerQPBaseCoefficientNumeric,if_pos,if_neg,
          Nat.add_sub_cancel_left]
    | positiveUpper i =>
        have hBound := i.isLt
        rw [hRow]
        simp (disch:=omega) only [spernerQPBaseCoefficientNumeric,if_pos,if_neg,
          Nat.add_sub_cancel_left]
    | positiveAboveXi i =>
        have hBound := i.isLt
        rw [hRow]
        simp (disch:=omega) only [spernerQPBaseCoefficientNumeric,if_pos,if_neg,
          Nat.add_sub_cancel_left]
  rw [hNumeric]
  cases row <;> cases col
  all_goals simp only [hCol,baseDelta,spernerQPRowCoefficient,Fin.ext_iff]
  all_goals clear hNumeric hRow hRectangle hCol
  all_goals first | omega | (split_ifs <;> norm_num <;> omega)

end FairDivision.FE
