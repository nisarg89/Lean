import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPTightMaskOneRowRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPRowValueByKind
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPRhsNumeric
import Mathlib.Tactic

/-!
# Numbered FE row slack in upper-bound orientation

The literal FE inequality uses a lower-bound row value, while the
costed RHS selector returns the negative of the manuscript RHS.
Their sum is precisely the slack tested by the detected-tight mask.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPNumberedSlackIdentity

open FairDivision.FE

/-- Pure identity used when composing the costed row-value and upper-RHS
selectors. The `positiveXi` auxiliary coordinate is canonicalized in
the row-value theorem through `spernerQPPositivePart`. -/
theorem row_value_add_upper_rhs_eq_slack
    (q : SpernerQPPaddedKKTQuery)
    (i : Fin (spernerQPRowCount q.n q.m)) :
    spernerQPRowValueByKind q.x
        (SpernerQPBaseRowKindRAM.baseKind q.n q.m i.val)
        (SpernerQPBaseRowKindRAM.baseLocal q.n q.m i.val) +
      spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w i.val =
        SpernerQPTightMaskOneRowRAM.slack q i := by
  let row := (spernerQPRowFinEquiv q.n q.m).symm i
  have hrow := spernerQPRowValueByKind_correct q.x row
  have hrhs := spernerQPBaseUpperRhsNumeric_correct
    q.v q.rho q.M₀ q.w row
  have hcode : ((spernerQPRowFinEquiv q.n q.m) row).val = i.val := by
    simp [row]
  rw [hcode] at hrow hrhs
  simp only [SpernerQPTightMaskOneRowRAM.slack, row]
  rw [hrow, hrhs]
  ring

end FairDivision.FE.SpernerQPNumberedSlackIdentity
