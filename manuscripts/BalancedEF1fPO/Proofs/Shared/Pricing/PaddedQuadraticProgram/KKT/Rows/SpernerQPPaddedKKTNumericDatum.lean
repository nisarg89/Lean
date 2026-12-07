import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericSplitMatrix
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericRhs
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTDatumContract
import Mathlib.Tactic

/-!
# One flat numeric datum for the fixed FE KKT LP

The flat program layout is matrix row-major, RHS, then zero objective.
The value formula below uses only natural-index arithmetic and the
numeric matrix/RHS tables. It is the exact specification for the uniform
IMP+ selector called once by `RamBuildVector` at every flat index.


-/

set_option autoImplicit false

namespace FairDivision.FE

private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m

/-- The natural-index value written into the LP data array. -/
def SpernerQPPaddedKKTQuery.numericDatum
    (q : SpernerQPPaddedKKTQuery) (i : ℕ) : ℚ :=
  if i < R q * S q then
    q.matrixNumeric (i / S q) (i % S q)
  else if i < R q * S q + R q then
    q.rhsNumeric (i - R q * S q)
  else 0

/-- A source-level equality, with no runtime claim. -/
theorem SpernerQPPaddedKKTQuery.numericDatum_eq_programDatum
    (q : SpernerQPPaddedKKTQuery)
    (i : Fin (R q * S q + R q + S q)) :
    q.numericDatum i.val = q.programDatum i := by
  change Fin
    (spernerQPPaddedKKTRowCount q.n q.m *
        spernerQPPaddedKKTSplitCount q.n q.m +
      spernerQPPaddedKKTRowCount q.n q.m +
      spernerQPPaddedKKTSplitCount q.n q.m) at i
  let P : Lax109476.LinearProgram.Program ℚ
      (spernerQPPaddedKKTRowCount q.n q.m)
      (spernerQPPaddedKKTSplitCount q.n q.m) :=
    spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
      (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
        q.x q.D q.C)
  have hMatrix
      (r : Fin (spernerQPPaddedKKTRowCount q.n q.m))
      (c : Fin (spernerQPPaddedKKTSplitCount q.n q.m)) :
      q.matrixNumeric r.val c.val = P.A r c := by
    have hEntry := q.matrixNumeric_correct
      ((spernerQPPaddedKKTRowFinEquiv q.n q.m).symm r)
      ((spernerQPPaddedKKTSplitFinEquiv q.n q.m).symm c)
    change q.matrixNumeric
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m)
          ((spernerQPPaddedKKTRowFinEquiv q.n q.m).symm r)).val
        ((spernerQPPaddedKKTSplitFinEquiv q.n q.m)
          ((spernerQPPaddedKKTSplitFinEquiv q.n q.m).symm c)).val =
      P.A
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m)
          ((spernerQPPaddedKKTRowFinEquiv q.n q.m).symm r))
        ((spernerQPPaddedKKTSplitFinEquiv q.n q.m)
          ((spernerQPPaddedKKTSplitFinEquiv q.n q.m).symm c)) at hEntry
    simpa only [Equiv.apply_symm_apply] using hEntry
  have hRhs (r : Fin (spernerQPPaddedKKTRowCount q.n q.m)) :
      q.rhsNumeric r.val = P.b r := by
    have hEntry := q.rhsNumeric_correct
      ((spernerQPPaddedKKTRowFinEquiv q.n q.m).symm r)
    change q.rhsNumeric
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m)
          ((spernerQPPaddedKKTRowFinEquiv q.n q.m).symm r)).val =
      P.b ((spernerQPPaddedKKTRowFinEquiv q.n q.m)
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m).symm r)) at hEntry
    simpa only [Equiv.apply_symm_apply] using hEntry
  calc
    q.numericDatum i.val =
        FairDivision.Optimization.flatProgramDatum P i := by
      change
        (if i.val < spernerQPPaddedKKTRowCount q.n q.m *
            spernerQPPaddedKKTSplitCount q.n q.m then
          q.matrixNumeric
            (i.val / spernerQPPaddedKKTSplitCount q.n q.m)
            (i.val % spernerQPPaddedKKTSplitCount q.n q.m)
        else if i.val < spernerQPPaddedKKTRowCount q.n q.m *
            spernerQPPaddedKKTSplitCount q.n q.m +
            spernerQPPaddedKKTRowCount q.n q.m then
          q.rhsNumeric (i.val - spernerQPPaddedKKTRowCount q.n q.m *
            spernerQPPaddedKKTSplitCount q.n q.m)
        else 0) = FairDivision.Optimization.flatProgramDatum P i
      unfold FairDivision.Optimization.flatProgramDatum
      by_cases hA : i.val < spernerQPPaddedKKTRowCount q.n q.m *
          spernerQPPaddedKKTSplitCount q.n q.m
      · simp only [if_pos hA, dif_pos hA]
        let k : Fin (spernerQPPaddedKKTRowCount q.n q.m *
            spernerQPPaddedKKTSplitCount q.n q.m) := ⟨i.val, hA⟩
        change q.matrixNumeric k.divNat.val k.modNat.val =
          P.A k.divNat k.modNat
        exact hMatrix k.divNat k.modNat
      · by_cases hb : i.val < spernerQPPaddedKKTRowCount q.n q.m *
            spernerQPPaddedKKTSplitCount q.n q.m +
            spernerQPPaddedKKTRowCount q.n q.m
        · simp only [if_neg hA, dif_neg hA, if_pos hb, dif_pos hb]
          let row : Fin (spernerQPPaddedKKTRowCount q.n q.m) :=
            ⟨i.val - spernerQPPaddedKKTRowCount q.n q.m *
              spernerQPPaddedKKTSplitCount q.n q.m, by omega⟩
          change q.rhsNumeric row.val = P.b row
          exact hRhs row
        · simp only [if_neg hA, dif_neg hA, if_neg hb, dif_neg hb]
          rfl
    _ = q.programDatum i := by
      rfl

/-- The numeric selector contract is the exact flat Lax program datum. -/
theorem SpernerQPPaddedKKTQuery.numericDatum_eq_flat_getD
    (q : SpernerQPPaddedKKTQuery)
    (i : Fin (R q * S q + R q + S q)) :
    q.numericDatum i.val =
      (FairDivision.Optimization.flatProgramData
        (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
            q.x q.D q.C))).getD i.val 0 := by
  change Fin
    (spernerQPPaddedKKTRowCount q.n q.m *
        spernerQPPaddedKKTSplitCount q.n q.m +
      spernerQPPaddedKKTRowCount q.n q.m +
      spernerQPPaddedKKTSplitCount q.n q.m) at i
  have hFlat :
      (FairDivision.Optimization.flatProgramData
        (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
            q.x q.D q.C))).getD i.val 0 = q.programDatum i :=
    q.program_data_getD i
  exact (q.numericDatum_eq_programDatum i).trans hFlat.symm

end FairDivision.FE
