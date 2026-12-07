import Mathlib.Data.List.GetD
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseCoefficientNumeric
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPRhsNumeric
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericLayout
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskWordBridge
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryWords
import Mathlib.Tactic

/-!
# Numeric value contract for the six-family padded KKT matrix

The costed LP datum selector is most easily audited against this direct
natural-index formula. It uses the literal FE row coefficient, the diagonal
QP coefficient, and one bit of the detected active-row mask. No active-set
size appears in its shape. The Lax upper-bound orientation and split sign
are applied in a separate flat datum wrapper.


-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FairDivision.FE

private def R (q : SpernerQPPaddedKKTQuery) := spernerQPRowCount q.n q.m
private def V (q : SpernerQPPaddedKKTQuery) := q.n + (q.m + q.n)
private def unit (a b : ℕ) : ℚ := if a = b then 1 else 0

def SpernerQPPaddedKKTQuery.maskNumeric
    (q : SpernerQPPaddedKKTQuery) (r : ℕ) : Bool :=
  (spernerQPDetectedTightMaskWord
    q.v q.rho q.M₀ q.w q.x q.D q.C).getD r false

def SpernerQPPaddedKKTQuery.quadraticNumeric
    (q : SpernerQPPaddedKKTQuery) (c : ℕ) : ℚ :=
  if c < q.n + q.m then 2 * q.lam else 0

def SpernerQPPaddedKKTQuery.unsplitColumnCode
    (q : SpernerQPPaddedKKTQuery)
    (col : PaddedKKTColumn (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m)) : ℕ :=
  match col with
  | .inl j => ((spernerQPVarFinEquiv q.n q.m) j).val
  | .inr r => V q + ((spernerQPRowFinEquiv q.n q.m) r).val

/-- Lower-bound KKT coefficient before the nonnegative-variable split. -/
def SpernerQPPaddedKKTQuery.unsplitMatrixNumeric
    (q : SpernerQPPaddedKKTQuery) (row col : ℕ) : ℚ :=
  if row < R q then
    if col < V q then
      spernerQPBaseCoefficientNumeric q.n q.m row col
    else 0
  else if row < 2 * R q then
    if col < V q then 0 else unit (row - R q) (col - V q)
  else if row < 2 * R q + V q then
    if col < V q then
      -(unit (row - 2 * R q) col * q.quadraticNumeric col)
    else spernerQPBaseCoefficientNumeric q.n q.m
      (col - V q) (row - 2 * R q)
  else if row < 2 * R q + 2 * V q then
    if col < V q then
      unit (row - (2 * R q + V q)) col * q.quadraticNumeric col
    else -spernerQPBaseCoefficientNumeric q.n q.m
      (col - V q) (row - (2 * R q + V q))
  else if row < 3 * R q + 2 * V q then
    if col < V q then
      if q.maskNumeric (row - (2 * R q + 2 * V q)) then
        -spernerQPBaseCoefficientNumeric q.n q.m
          (row - (2 * R q + 2 * V q)) col
      else 0
    else 0
  else
    if col < V q then 0
    else if q.maskNumeric (row - (3 * R q + 2 * V q)) then 0
    else -unit (row - (3 * R q + 2 * V q)) (col - V q)

theorem SpernerQPPaddedKKTQuery.maskNumeric_correct
    (q : SpernerQPPaddedKKTQuery) (row : SpernerQPRow q.n q.m) :
    q.maskNumeric ((spernerQPRowFinEquiv q.n q.m) row).val =
      spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
        q.x q.D q.C row := by
  let k := (spernerQPRowFinEquiv q.n q.m) row
  have hk : k.val < (spernerQPDetectedTightMaskWord
      q.v q.rho q.M₀ q.w q.x q.D q.C).length := by
    simpa [spernerQPDetectedTightMaskWord] using k.isLt
  rw [SpernerQPPaddedKKTQuery.maskNumeric,
    List.getD_eq_getElem _ _ hk]
  exact (spernerQPPaddedDetectedMask_eq_word_get
    q.v q.rho q.M₀ q.w q.x q.D q.C row).symm

theorem SpernerQPPaddedKKTQuery.quadraticNumeric_correct
    (q : SpernerQPPaddedKKTQuery) (col : SpernerQPVar q.n q.m) :
    q.quadraticNumeric ((spernerQPVarFinEquiv q.n q.m) col).val =
      spernerQPQuadratic q.lam col := by
  cases col with
  | xi i =>
      have hIndex : ((spernerQPVarFinEquiv q.n q.m) (.xi i)).val = i.val :=
        spernerQPVar_xi_index i
      have hi := i.isLt
      have hlt : i.val < q.n + q.m := by omega
      rw [hIndex]
      simp [SpernerQPPaddedKKTQuery.quadraticNumeric,
        spernerQPQuadratic, hlt]
  | price g =>
      have hIndex : ((spernerQPVarFinEquiv q.n q.m) (.price g)).val =
          q.n + g.val := spernerQPVar_price_index g
      have hg := g.isLt
      have hlt : q.n + g.val < q.n + q.m := by omega
      rw [hIndex]
      simp [SpernerQPPaddedKKTQuery.quadraticNumeric,
        spernerQPQuadratic, hlt]
  | positiveXi i =>
      have hIndex : ((spernerQPVarFinEquiv q.n q.m) (.positiveXi i)).val =
          q.n + q.m + i.val := spernerQPVar_positiveXi_index i
      have hNot : ¬q.n + q.m + i.val < q.n + q.m := by omega
      rw [hIndex]
      simp [SpernerQPPaddedKKTQuery.quadraticNumeric,
        spernerQPQuadratic, hNot]

/-- The numeric formula reproduces every constructor of the fixed weak
KKT matrix before splitting unrestricted variables. -/
theorem SpernerQPPaddedKKTQuery.unsplitMatrixNumeric_correct
    (q : SpernerQPPaddedKKTQuery)
    (row : PaddedKKTRow (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m))
    (col : PaddedKKTColumn (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m)) :
    q.unsplitMatrixNumeric
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) row).val
        (q.unsplitColumnCode col) =
      paddedKKTMatrix (spernerQPQuadratic q.lam)
        spernerQPRowCoefficient
        (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
          q.x q.D q.C) row col := by
  have hprimal (r : SpernerQPRow q.n q.m) :
      ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.primal r)).val =
        ((spernerQPRowFinEquiv q.n q.m) r).val :=
    padded_primal_row_index r
  have hmultiplier (r : SpernerQPRow q.n q.m) :
      ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.multiplier r)).val =
        R q + ((spernerQPRowFinEquiv q.n q.m) r).val :=
    padded_multiplier_row_index r
  have hlower (j : SpernerQPVar q.n q.m) :
      ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.stationarityLower j)).val =
        2 * R q + ((spernerQPVarFinEquiv q.n q.m) j).val :=
    padded_stationarityLower_row_index j
  have hupper (j : SpernerQPVar q.n q.m) :
      ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.stationarityUpper j)).val =
        2 * R q + V q + ((spernerQPVarFinEquiv q.n q.m) j).val :=
    padded_stationarityUpper_row_index j
  have htight (r : SpernerQPRow q.n q.m) :
      ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.tightUpper r)).val =
        2 * R q + 2 * V q + ((spernerQPRowFinEquiv q.n q.m) r).val :=
    padded_tightUpper_row_index r
  have hinactive (r : SpernerQPRow q.n q.m) :
      ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.inactiveZero r)).val =
        3 * R q + 2 * V q + ((spernerQPRowFinEquiv q.n q.m) r).val :=
    padded_inactiveZero_row_index r
  have hNumeric (j : ℕ) :
      q.unsplitMatrixNumeric
          ((spernerQPPaddedKKTRowFinEquiv q.n q.m) row).val j =
        (match row with
        | .primal r =>
            if j < V q then spernerQPBaseCoefficientNumeric q.n q.m
              ((spernerQPRowFinEquiv q.n q.m) r).val j else 0
        | .multiplier r =>
            if j < V q then 0 else
              unit ((spernerQPRowFinEquiv q.n q.m) r).val (j - V q)
        | .stationarityLower k =>
            if j < V q then
              -(unit ((spernerQPVarFinEquiv q.n q.m) k).val j *
                q.quadraticNumeric j)
            else spernerQPBaseCoefficientNumeric q.n q.m (j - V q)
              ((spernerQPVarFinEquiv q.n q.m) k).val
        | .stationarityUpper k =>
            if j < V q then
              unit ((spernerQPVarFinEquiv q.n q.m) k).val j *
                q.quadraticNumeric j
            else -spernerQPBaseCoefficientNumeric q.n q.m (j - V q)
              ((spernerQPVarFinEquiv q.n q.m) k).val
        | .tightUpper r =>
            if j < V q then
              if q.maskNumeric ((spernerQPRowFinEquiv q.n q.m) r).val then
                -spernerQPBaseCoefficientNumeric q.n q.m
                  ((spernerQPRowFinEquiv q.n q.m) r).val j else 0
            else 0
        | .inactiveZero r =>
            if j < V q then 0 else
              if q.maskNumeric ((spernerQPRowFinEquiv q.n q.m) r).val then 0
              else -unit ((spernerQPRowFinEquiv q.n q.m) r).val (j - V q)) := by
    cases row with
    | primal r =>
        have hr : ((spernerQPRowFinEquiv q.n q.m) r).val < R q :=
          ((spernerQPRowFinEquiv q.n q.m) r).isLt
        rw [hprimal]
        simp (disch := omega) only [SpernerQPPaddedKKTQuery.unsplitMatrixNumeric,
          if_pos, if_neg]
    | multiplier r =>
        have hr : ((spernerQPRowFinEquiv q.n q.m) r).val < R q :=
          ((spernerQPRowFinEquiv q.n q.m) r).isLt
        rw [hmultiplier]
        simp (disch := omega) only [SpernerQPPaddedKKTQuery.unsplitMatrixNumeric,
          if_pos, if_neg, Nat.add_sub_cancel_left]
    | stationarityLower k =>
        have hk : ((spernerQPVarFinEquiv q.n q.m) k).val < V q :=
          ((spernerQPVarFinEquiv q.n q.m) k).isLt
        rw [hlower]
        simp (disch := omega) only [SpernerQPPaddedKKTQuery.unsplitMatrixNumeric,
          if_pos, if_neg, Nat.add_sub_cancel_left]
    | stationarityUpper k =>
        have hk : ((spernerQPVarFinEquiv q.n q.m) k).val < V q :=
          ((spernerQPVarFinEquiv q.n q.m) k).isLt
        rw [hupper]
        simp (disch := omega) only [SpernerQPPaddedKKTQuery.unsplitMatrixNumeric,
          if_pos, if_neg, Nat.add_sub_cancel_left]
    | tightUpper r =>
        have hr : ((spernerQPRowFinEquiv q.n q.m) r).val < R q :=
          ((spernerQPRowFinEquiv q.n q.m) r).isLt
        rw [htight]
        simp (disch := omega) only [SpernerQPPaddedKKTQuery.unsplitMatrixNumeric,
          if_pos, if_neg, Nat.add_sub_cancel_left]
    | inactiveZero r =>
        rw [hinactive]
        simp (disch := omega) only [SpernerQPPaddedKKTQuery.unsplitMatrixNumeric,
          if_pos, if_neg, Nat.add_sub_cancel_left]
  have hVarBound (j : SpernerQPVar q.n q.m) :
      ((spernerQPVarFinEquiv q.n q.m) j).val < V q :=
    ((spernerQPVarFinEquiv q.n q.m) j).isLt
  have hMultiplierNot (r : SpernerQPRow q.n q.m) :
      ¬V q + ((spernerQPRowFinEquiv q.n q.m) r).val < V q := by omega
  rw [hNumeric]
  cases row <;> cases col <;>
    simp [SpernerQPPaddedKKTQuery.unsplitColumnCode,
      hVarBound, hMultiplierNot,
      spernerQPBaseCoefficientNumeric_correct,
      SpernerQPPaddedKKTQuery.quadraticNumeric_correct,
      SpernerQPPaddedKKTQuery.maskNumeric_correct,
      paddedKKTMatrix, unit, R, V, Fin.val_inj,
      Equiv.apply_eq_iff_eq] <;>
    (try split_ifs) <;> simp_all

end FairDivision.FE
