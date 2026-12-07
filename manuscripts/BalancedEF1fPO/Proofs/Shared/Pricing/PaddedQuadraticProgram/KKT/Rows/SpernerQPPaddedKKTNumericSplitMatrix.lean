import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericMatrix
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTDatumContract
import Mathlib.Tactic

/-!
# Numeric split-column and Lax-orientation KKT matrix value

The first half of LP columns represents positive copies of unrestricted
KKT coordinates and reverses the lower-bound matrix sign. The second half
represents negative copies and restores that sign. This is the exact
natural-index contract for the costed matrix-entry command.


-/

set_option autoImplicit false

namespace FairDivision.FE

private def U (q : SpernerQPPaddedKKTQuery) :=
  q.n + (q.m + q.n) + spernerQPRowCount q.n q.m

/-- Upper-bound Lax coefficient at a numeric padded row and split column. -/
def SpernerQPPaddedKKTQuery.matrixNumeric
    (q : SpernerQPPaddedKKTQuery) (row col : ℕ) : ℚ :=
  if col < U q then -q.unsplitMatrixNumeric row col
  else q.unsplitMatrixNumeric row (col - U q)

theorem SpernerQPPaddedKKTQuery.positive_split_code
    (q : SpernerQPPaddedKKTQuery)
    (col : PaddedKKTColumn (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m)) :
    ((spernerQPPaddedKKTSplitFinEquiv q.n q.m)
      (.inl col)).val = q.unsplitColumnCode col := by
  cases col with
  | inl j =>
      change ((spernerQPPaddedKKTSplitFinEquiv q.n q.m)
        (.inl (.inl j))).val = ((spernerQPVarFinEquiv q.n q.m) j).val
      exact spernerQPPaddedKKT_positive_var_index j
  | inr r =>
      change ((spernerQPPaddedKKTSplitFinEquiv q.n q.m)
        (.inl (.inr r))).val =
          q.n + (q.m + q.n) + ((spernerQPRowFinEquiv q.n q.m) r).val
      exact padded_positive_multiplier_index r

theorem SpernerQPPaddedKKTQuery.negative_split_code
    (q : SpernerQPPaddedKKTQuery)
    (col : PaddedKKTColumn (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m)) :
    ((spernerQPPaddedKKTSplitFinEquiv q.n q.m)
      (.inr col)).val = U q + q.unsplitColumnCode col := by
  cases col with
  | inl j =>
      change ((spernerQPPaddedKKTSplitFinEquiv q.n q.m)
        (.inr (.inl j))).val =
          q.n + (q.m + q.n) + spernerQPRowCount q.n q.m +
            ((spernerQPVarFinEquiv q.n q.m) j).val
      exact spernerQPPaddedKKT_negative_var_index j
  | inr r =>
      have hIndex : ((spernerQPPaddedKKTSplitFinEquiv q.n q.m)
          (.inr (.inr r))).val =
            2 * (q.n + (q.m + q.n)) + spernerQPRowCount q.n q.m +
              ((spernerQPRowFinEquiv q.n q.m) r).val :=
        padded_negative_multiplier_index r
      rw [hIndex]
      change 2 * (q.n + (q.m + q.n)) + spernerQPRowCount q.n q.m +
          ((spernerQPRowFinEquiv q.n q.m) r).val =
        (q.n + (q.m + q.n) + spernerQPRowCount q.n q.m) +
          (q.n + (q.m + q.n) + ((spernerQPRowFinEquiv q.n q.m) r).val)
      omega

theorem SpernerQPPaddedKKTQuery.unsplitColumnCode_lt
    (q : SpernerQPPaddedKKTQuery)
    (col : PaddedKKTColumn (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m)) :
    q.unsplitColumnCode col < U q := by
  cases col with
  | inl j =>
      have hj := ((spernerQPVarFinEquiv q.n q.m) j).isLt
      change ((spernerQPVarFinEquiv q.n q.m) j).val <
        q.n + (q.m + q.n) + spernerQPRowCount q.n q.m
      omega
  | inr r =>
      have hr := ((spernerQPRowFinEquiv q.n q.m) r).isLt
      change q.n + (q.m + q.n) + ((spernerQPRowFinEquiv q.n q.m) r).val <
        q.n + (q.m + q.n) + spernerQPRowCount q.n q.m
      omega

/-- Numeric matrix values agree with the exact fixed-shape Lax program. -/
theorem SpernerQPPaddedKKTQuery.matrixNumeric_correct
    (q : SpernerQPPaddedKKTQuery)
    (row : PaddedKKTRow (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m))
    (col : PaddedKKTSplitColumn (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m)) :
    q.matrixNumeric
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) row).val
        ((spernerQPPaddedKKTSplitFinEquiv q.n q.m) col).val =
      (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
        (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
          q.x q.D q.C)).A
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) row)
        ((spernerQPPaddedKKTSplitFinEquiv q.n q.m) col) := by
  cases col with
  | inl col =>
      rw [SpernerQPPaddedKKTQuery.positive_split_code,
        SpernerQPPaddedKKTQuery.matrixNumeric,
        if_pos (q.unsplitColumnCode_lt col),
        SpernerQPPaddedKKTQuery.unsplitMatrixNumeric_correct]
      exact (q.program_positive_split_entry row col).symm
  | inr col =>
      have hnot : ¬U q + q.unsplitColumnCode col < U q := by omega
      rw [SpernerQPPaddedKKTQuery.negative_split_code,
        SpernerQPPaddedKKTQuery.matrixNumeric, if_neg hnot,
        Nat.add_sub_cancel_left,
        SpernerQPPaddedKKTQuery.unsplitMatrixNumeric_correct]
      exact (q.program_negative_split_entry row col).symm

end FairDivision.FE
