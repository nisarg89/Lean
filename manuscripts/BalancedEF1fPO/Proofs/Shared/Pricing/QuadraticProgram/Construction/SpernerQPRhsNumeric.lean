import Mathlib.Data.List.GetD
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPRowNumericLayout
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualRowDivMod
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPVarNumericDecode
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix
import Lax109476Proofs.RamMatrixStorage
import Mathlib.Tactic

/-!
# Numeric RHS and linear-objective entries for the FE QP

The first RHS block reads a row-major valuation and one agent weight.
The remaining seven blocks are zero or the common box parameter. This
function returns the upper-bound Lax orientation, namely the negative of
the manuscript's lower-bound RHS. It is the value contract for a fixed
RAM RHS selector.


-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE

open Lax109476Proofs.RamMatrixStorage

/-- The negative primal-row RHS in numeric FE row order. -/
def spernerQPBaseUpperRhsNumeric {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (r : ℕ) : ℚ :=
  if r < n * m then
    -((rho + (1 - (n : ℚ) * rho) *
        (List.ofFn w).getD (r / m) 0) *
      (flatten v).getD r 0)
  else if r < n * m + 2 * n + 2 * m then M₀
  else if r < n * m + 3 * n + 2 * m then 0
  else if r < n * m + 4 * n + 2 * m then M₀
  else 0

theorem weight_getD {n : ℕ}
    (w : Fin n → ℚ) (i : Fin n) :
    (List.ofFn w).getD i.val 0 = w i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt)]
  simp

theorem valuation_getD {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    (flatten v).getD (g.val + m * i.val) 0 = v i g := by
  have hk : g.val + m * i.val < (flatten v).length := by
    simpa [flatten, Nat.add_comm, Nat.mul_comm] using
      (Lax109476Proofs.RamMatrixStorage.row_index_lt i g)
  rw [List.getD_eq_getElem _ _ hk]
  simpa [Nat.add_comm, Nat.mul_comm] using
    (Lax109476Proofs.RamMatrixStorage.flatten_entry v i g)

/-- The numeric selector agrees with all eight typed FE row families. -/
theorem spernerQPBaseUpperRhsNumeric_correct {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (row : SpernerQPRow n m) :
    spernerQPBaseUpperRhsNumeric v rho M₀ w
        ((spernerQPRowFinEquiv n m) row).val =
      -(spernerQPRhs v rho M₀ row).eval w := by
  cases row with
  | dual i g =>
      have hIndex : ((spernerQPRowFinEquiv n m) (.dual i g)).val=g.val+m*i.val :=
        spernerQPRow_dual_index i g
      have hRectangle : g.val+m*i.val<n*m := by
        simpa only [Nat.add_comm,Nat.mul_comm] using
          Lax109476Proofs.RamMatrixStorage.row_index_lt i g
      rw [hIndex,spernerQPBaseUpperRhsNumeric,if_pos hRectangle,
        spernerQP_dual_row_quotient,weight_getD,valuation_getD,spernerQPRhs_dual_eval]
      rfl
  | xiLower i =>
      have hIndex : ((spernerQPRowFinEquiv n m) (.xiLower i)).val=n * m + i.val :=
        spernerQPRow_xiLower_index i
      have hBound := i.isLt
      rw [hIndex]
      simp only [spernerQPBaseUpperRhsNumeric,spernerQPRhs,RationalAffine.eval_const]
      split_ifs <;> simp_all <;> omega
  | xiUpper i =>
      have hIndex : ((spernerQPRowFinEquiv n m) (.xiUpper i)).val=n * m + n + i.val :=
        spernerQPRow_xiUpper_index i
      have hBound := i.isLt
      rw [hIndex]
      simp only [spernerQPBaseUpperRhsNumeric,spernerQPRhs,RationalAffine.eval_const]
      split_ifs <;> simp_all <;> omega
  | priceLower g =>
      have hIndex : ((spernerQPRowFinEquiv n m) (.priceLower g)).val=n * m + 2 * n + g.val :=
        spernerQPRow_priceLower_index g
      have hBound := g.isLt
      rw [hIndex]
      simp only [spernerQPBaseUpperRhsNumeric,spernerQPRhs,RationalAffine.eval_const]
      split_ifs <;> simp_all <;> omega
  | priceUpper g =>
      have hIndex : ((spernerQPRowFinEquiv n m) (.priceUpper g)).val=n * m + 2 * n + m + g.val :=
        spernerQPRow_priceUpper_index g
      have hBound := g.isLt
      rw [hIndex]
      simp only [spernerQPBaseUpperRhsNumeric,spernerQPRhs,RationalAffine.eval_const]
      split_ifs <;> simp_all <;> omega
  | positiveLower i =>
      have hIndex : ((spernerQPRowFinEquiv n m) (.positiveLower i)).val=n * m + 2 * n + 2 * m + i.val :=
        spernerQPRow_positiveLower_index i
      have hBound := i.isLt
      rw [hIndex]
      simp only [spernerQPBaseUpperRhsNumeric,spernerQPRhs,RationalAffine.eval_const]
      split_ifs <;> simp_all <;> omega
  | positiveUpper i =>
      have hIndex : ((spernerQPRowFinEquiv n m) (.positiveUpper i)).val=n * m + 3 * n + 2 * m + i.val :=
        spernerQPRow_positiveUpper_index i
      have hBound := i.isLt
      rw [hIndex]
      simp only [spernerQPBaseUpperRhsNumeric,spernerQPRhs,RationalAffine.eval_const]
      split_ifs <;> simp_all <;> omega
  | positiveAboveXi i =>
      have hIndex : ((spernerQPRowFinEquiv n m) (.positiveAboveXi i)).val=n * m + 4 * n + 2 * m + i.val :=
        spernerQPRow_positiveAboveXi_index i
      have hBound := i.isLt
      rw [hIndex]
      simp only [spernerQPBaseUpperRhsNumeric,spernerQPRhs,RationalAffine.eval_const]
      split_ifs <;> simp_all <;> omega

/-- The stationarity RHS is a two-value numeric array. -/
def spernerQPLinearNumeric (n m c : ℕ) : ℚ :=
  if c < n then ((m / n : ℕ) : ℚ) else 1

theorem spernerQPLinearNumeric_correct {n m : ℕ}
    (col : SpernerQPVar n m) :
    spernerQPLinearNumeric n m
        ((spernerQPVarFinEquiv n m) col).val =
      spernerQPLinear col := by
  cases col with
  | xi i =>
      simp [spernerQPLinearNumeric, spernerQPVar_xi_index,
        spernerQPLinear, i.isLt]
  | price g =>
      simp [spernerQPLinearNumeric, spernerQPVar_price_index,
        spernerQPLinear] <;> omega
  | positiveXi i =>
      have hIndex : ((spernerQPVarFinEquiv n m) (.positiveXi i)).val=n+m+i.val :=
        spernerQPVar_positiveXi_index i
      have hNot : ¬n+m+i.val<n := by omega
      rw [hIndex]
      simp [spernerQPLinearNumeric,spernerQPLinear,hNot]

end FairDivision.FE
