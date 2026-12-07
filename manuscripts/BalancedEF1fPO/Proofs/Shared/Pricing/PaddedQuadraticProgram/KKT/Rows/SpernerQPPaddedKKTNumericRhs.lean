import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericMatrix
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTRhsCases
import Mathlib.Tactic

/-!
# Numeric RHS of the fixed-shape padded KKT LP

The six consecutive row families have RHS values `-b`, zero, `-c`,
`c`, enabled `b`, and zero. The base FE RHS itself has one valuation
branch and seven constant branches. This is the exact value contract for
the costed RHS entry selector.


-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE

private def R (q : SpernerQPPaddedKKTQuery) := spernerQPRowCount q.n q.m
private def V (q : SpernerQPPaddedKKTQuery) := q.n + (q.m + q.n)

/-- Numeric Lax upper-bound RHS at a padded KKT row. -/
def SpernerQPPaddedKKTQuery.rhsNumeric
    (q : SpernerQPPaddedKKTQuery) (row : ℕ) : ℚ :=
  if row < R q then
    spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w row
  else if row < 2 * R q then 0
  else if row < 2 * R q + V q then
    -spernerQPLinearNumeric q.n q.m (row - 2 * R q)
  else if row < 2 * R q + 2 * V q then
    spernerQPLinearNumeric q.n q.m (row - (2 * R q + V q))
  else if row < 3 * R q + 2 * V q then
    if q.maskNumeric (row - (2 * R q + 2 * V q)) then
      -spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w
        (row - (2 * R q + 2 * V q))
    else 0
  else 0

/-- Numeric RHS and the exact Lax program agree for all six row families. -/
theorem SpernerQPPaddedKKTQuery.rhsNumeric_correct
    (q : SpernerQPPaddedKKTQuery)
    (row : PaddedKKTRow (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m)) :
    q.rhsNumeric
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) row).val =
      (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
        (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
          q.x q.D q.C)).b
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) row) := by
  cases row with
  | primal r =>
      have hRhs :
          (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
            (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
              q.x q.D q.C)).b
            ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.primal r)) =
              -(spernerQPRhs q.v q.rho q.M₀ r).eval q.w :=
        padded_rhs_primal q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
            q.x q.D q.C) r
      rw [hRhs]
      simp [SpernerQPPaddedKKTQuery.rhsNumeric,
        padded_primal_row_index,
        spernerQPBaseUpperRhsNumeric_correct,
        R, V]
  | multiplier r =>
      have hIndex :
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.multiplier r)).val =
          R q + ((spernerQPRowFinEquiv q.n q.m) r).val :=
        padded_multiplier_row_index r
      have hRhs :
          (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
            (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
              q.x q.D q.C)).b
            ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.multiplier r)) =
              0 :=
        padded_rhs_multiplier q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
            q.x q.D q.C) r
      rw [hRhs]
      simp [SpernerQPPaddedKKTQuery.rhsNumeric,
        hIndex,
        R, V] <;> (try split_ifs) <;> (try simp_all) <;> omega
  | stationarityLower j =>
      have hIndex :
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.stationarityLower j)).val =
          2 * R q + ((spernerQPVarFinEquiv q.n q.m) j).val :=
        padded_stationarityLower_row_index j
      have hRhs :
          (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
            (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
              q.x q.D q.C)).b
            ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.stationarityLower j)) =
              -spernerQPLinear j :=
        padded_rhs_stationarityLower q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
            q.x q.D q.C) j
      rw [hRhs]
      simp [SpernerQPPaddedKKTQuery.rhsNumeric,
        hIndex,
        spernerQPLinearNumeric_correct,
        R, V] <;> (try split_ifs) <;> (try simp_all) <;> omega
  | stationarityUpper j =>
      have hIndex :
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.stationarityUpper j)).val =
          2 * R q + V q + ((spernerQPVarFinEquiv q.n q.m) j).val :=
        padded_stationarityUpper_row_index j
      have hRhs :
          (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
            (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
              q.x q.D q.C)).b
            ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.stationarityUpper j)) =
              spernerQPLinear j :=
        padded_rhs_stationarityUpper q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
            q.x q.D q.C) j
      rw [hRhs]
      simp [SpernerQPPaddedKKTQuery.rhsNumeric,
        hIndex,
        spernerQPLinearNumeric_correct,
        R, V] <;> (try split_ifs) <;> (try simp_all) <;> omega
  | tightUpper r =>
      have hIndex :
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.tightUpper r)).val =
          2 * R q + 2 * V q + ((spernerQPRowFinEquiv q.n q.m) r).val :=
        padded_tightUpper_row_index r
      have hRhs :
          (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
            (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
              q.x q.D q.C)).b
            ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.tightUpper r)) =
              (if spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
                  q.x q.D q.C r then
                (spernerQPRhs q.v q.rho q.M₀ r).eval q.w
              else 0) :=
        padded_rhs_tightUpper q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
            q.x q.D q.C) r
      rw [hRhs]
      simp [SpernerQPPaddedKKTQuery.rhsNumeric,
        hIndex,
        SpernerQPPaddedKKTQuery.maskNumeric_correct,
        spernerQPBaseUpperRhsNumeric_correct,
        R, V] <;> (try split_ifs) <;> (try simp_all) <;> omega
  | inactiveZero r =>
      have hIndex :
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.inactiveZero r)).val =
          3 * R q + 2 * V q + ((spernerQPRowFinEquiv q.n q.m) r).val :=
        padded_inactiveZero_row_index r
      have hRhs :
          (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
            (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
              q.x q.D q.C)).b
            ((spernerQPPaddedKKTRowFinEquiv q.n q.m) (.inactiveZero r)) =
              0 :=
        padded_rhs_inactiveZero q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
            q.x q.D q.C) r
      rw [hRhs]
      simp [SpernerQPPaddedKKTQuery.rhsNumeric,
        hIndex,
        R, V] <;> (try split_ifs) <;> (try simp_all) <;> omega

end FairDivision.FE
