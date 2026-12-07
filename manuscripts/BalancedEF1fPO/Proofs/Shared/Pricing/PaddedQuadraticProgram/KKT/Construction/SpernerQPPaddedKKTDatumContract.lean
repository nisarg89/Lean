import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryWords
import ArithmeticPrograms.LinearProgramming.LaxFlatProgramDatum

/-!
# Exact indexed data contract for the fixed padded KKT LP

The costed LP array builder uses one flat index.  The matrix part is the
negative of the six-family weak KKT matrix, with the second half of split
columns reversing that sign.  The RHS part is the negative weak-row bound,
and the objective part is zero.  This file fixes the mathematical value
required of the eventual uniform RAM selector at every index.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram
open FairDivision.Optimization

private def qR (q : SpernerQPPaddedKKTQuery) : ℕ :=
  spernerQPPaddedKKTRowCount q.n q.m

private def qS (q : SpernerQPPaddedKKTQuery) : ℕ :=
  spernerQPPaddedKKTSplitCount q.n q.m

private def qMask (q : SpernerQPPaddedKKTQuery) :
    SpernerQPRow q.n q.m → Bool :=
  spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
    q.x q.D q.C

/-- The zero-based flat entry in the exact program sent to Lax. -/
def SpernerQPPaddedKKTQuery.programDatum
    (q : SpernerQPPaddedKKTQuery)
    (i : Fin (qR q * qS q + qR q + qS q)) : ℚ :=
  if hA : i.val < qR q * qS q then
    let k : Fin (qR q * qS q) := ⟨i.val, hA⟩;
    let row := (spernerQPPaddedKKTRowFinEquiv q.n q.m).symm k.divNat;
    let col := (spernerQPPaddedKKTSplitFinEquiv q.n q.m).symm k.modNat;
    -paddedKKTSplitMatrix (spernerQPQuadratic q.lam)
      spernerQPRowCoefficient (qMask q) row col
  else if hb : i.val < qR q * qS q + qR q then
    let row : Fin (qR q) :=
      ⟨i.val - qR q * qS q, by omega⟩;
    -paddedKKTRhs spernerQPLinear
      (fun r => (spernerQPRhs q.v q.rho q.M₀ r).eval q.w)
      (qMask q)
      ((spernerQPPaddedKKTRowFinEquiv q.n q.m).symm row)
  else 0

/-- The Lax matrix reverses the lower-bound KKT row orientation. -/
theorem SpernerQPPaddedKKTQuery.program_matrix_entry
    (q : SpernerQPPaddedKKTQuery)
    (row : Fin (qR q)) (col : Fin (qS q)) :
    (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
      (qMask q)).A row col =
      -paddedKKTSplitMatrix (spernerQPQuadratic q.lam)
        spernerQPRowCoefficient (qMask q)
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m).symm row)
        ((spernerQPPaddedKKTSplitFinEquiv q.n q.m).symm col) := by
  rfl

/-- The second split-column block has the opposite coefficient. -/
theorem SpernerQPPaddedKKTQuery.program_negative_split_entry
    (q : SpernerQPPaddedKKTQuery)
    (row : PaddedKKTRow (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m))
    (col : PaddedKKTColumn (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m)) :
    (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
      (qMask q)).A
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) row)
        ((spernerQPPaddedKKTSplitFinEquiv q.n q.m) (.inr col)) =
      paddedKKTMatrix (spernerQPQuadratic q.lam)
        spernerQPRowCoefficient (qMask q) row col := by
  simp [spernerQPPaddedKKTProgram,
    spernerQPPaddedKKTNonnegativeLP, paddedKKTNonnegativeLP,
    LaxFiniteLP.toLaxProgram, paddedKKTSplitMatrix]

/-- The first split-column block has the original lower-bound sign negated. -/
theorem SpernerQPPaddedKKTQuery.program_positive_split_entry
    (q : SpernerQPPaddedKKTQuery)
    (row : PaddedKKTRow (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m))
    (col : PaddedKKTColumn (SpernerQPVar q.n q.m)
      (SpernerQPRow q.n q.m)) :
    (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
      (qMask q)).A
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m) row)
        ((spernerQPPaddedKKTSplitFinEquiv q.n q.m) (.inl col)) =
      -paddedKKTMatrix (spernerQPQuadratic q.lam)
        spernerQPRowCoefficient (qMask q) row col := by
  simp [spernerQPPaddedKKTProgram,
    spernerQPPaddedKKTNonnegativeLP, paddedKKTNonnegativeLP,
    LaxFiniteLP.toLaxProgram, paddedKKTSplitMatrix]

theorem SpernerQPPaddedKKTQuery.program_rhs_entry
    (q : SpernerQPPaddedKKTQuery) (row : Fin (qR q)) :
    (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
      (qMask q)).b row =
      -paddedKKTRhs spernerQPLinear
        (fun r => (spernerQPRhs q.v q.rho q.M₀ r).eval q.w)
        (qMask q)
        ((spernerQPPaddedKKTRowFinEquiv q.n q.m).symm row) := by
  rfl

theorem SpernerQPPaddedKKTQuery.program_objective_entry
    (q : SpernerQPPaddedKKTQuery) (col : Fin (qS q)) :
    (spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
      (qMask q)).c col = 0 := by
  rfl

/-- The indexed contract is exactly the `getD` value that the generic
`RamBuildVector` loop stores. -/
theorem SpernerQPPaddedKKTQuery.program_data_getD
    (q : SpernerQPPaddedKKTQuery)
    (i : Fin (qR q * qS q + qR q + qS q)) :
    (flatProgramData (spernerQPPaddedKKTProgram
      q.v q.rho q.M₀ q.lam q.w (qMask q))).getD i.val 0 =
      q.programDatum i := by
  calc
    _ = flatProgramDatum (spernerQPPaddedKKTProgram
        q.v q.rho q.M₀ q.lam q.w (qMask q)) i :=
      flatProgramData_getD_eq_datum _ i
    _ = q.programDatum i := by
      rfl

end FairDivision.FE
