import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericMatrix
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowKindRAM
import Mathlib.Tactic

/-!
# Unsplit KKT matrix value by the six machine row families

This table is the semantic target of the costed matrix selector.  It
makes the row-local orientation explicit before the positive/negative
column split and the final Lax upper-bound sign reversal.


-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FairDivision.FE

private def V (q : SpernerQPPaddedKKTQuery) := q.n + (q.m + q.n)
private def unit (a b : ℕ) : ℚ := if a = b then 1 else 0

/-- Six-row-family lower-bound coefficient before split-column signs. -/
def spernerQPPaddedKKTMatrixByKind
    (q : SpernerQPPaddedKKTQuery)
    (kind «local» col : ℕ) : ℚ :=
  if kind = 0 then
    if col < V q then
      spernerQPBaseCoefficientNumeric q.n q.m «local» col
    else 0
  else if kind = 1 then
    if col < V q then 0 else unit «local» (col - V q)
  else if kind = 2 then
    if col < V q then
      -(unit «local» col * q.quadraticNumeric col)
    else spernerQPBaseCoefficientNumeric q.n q.m
      (col - V q) «local»
  else if kind = 3 then
    if col < V q then
      unit «local» col * q.quadraticNumeric col
    else -spernerQPBaseCoefficientNumeric q.n q.m
      (col - V q) «local»
  else if kind = 4 then
    if col < V q then
      if q.maskNumeric «local» then
        -spernerQPBaseCoefficientNumeric q.n q.m «local» col
      else 0
    else 0
  else
    if col < V q then 0
    else if q.maskNumeric «local» then 0
    else -unit «local» (col - V q)

theorem spernerQPPaddedKKTMatrixByKind_correct
    (q : SpernerQPPaddedKKTQuery)
    (row : Fin (spernerQPPaddedKKTRowCount q.n q.m))
    (col : ℕ) :
    spernerQPPaddedKKTMatrixByKind q
      (SpernerQPPaddedKKTRowKindRAM.paddedKind
        q.n q.m row.val)
      (SpernerQPPaddedKKTRowKindRAM.paddedLocal
        q.n q.m row.val) col =
      q.unsplitMatrixNumeric row.val col := by
  let R := spernerQPRowCount q.n q.m
  have hKind :
      SpernerQPPaddedKKTRowKindRAM.paddedKind q.n q.m row.val =
        (if row.val < R then 0
        else if row.val < 2 * R then 1
        else if row.val < 2 * R + V q then 2
        else if row.val < 2 * R + 2 * V q then 3
        else if row.val < 3 * R + 2 * V q then 4
        else 5) := rfl
  have hLocal :
      SpernerQPPaddedKKTRowKindRAM.paddedLocal q.n q.m row.val =
        (if row.val < R then row.val
        else if row.val < 2 * R then row.val - R
        else if row.val < 2 * R + V q then row.val - 2 * R
        else if row.val < 2 * R + 2 * V q then row.val - (2 * R + V q)
        else if row.val < 3 * R + 2 * V q then row.val - (2 * R + 2 * V q)
        else row.val - (3 * R + 2 * V q)) := rfl
  have hNumeric :
      q.unsplitMatrixNumeric row.val col =
        (if row.val < R then
          spernerQPPaddedKKTMatrixByKind q 0 row.val col
        else if row.val < 2 * R then
          spernerQPPaddedKKTMatrixByKind q 1 (row.val - R) col
        else if row.val < 2 * R + V q then
          spernerQPPaddedKKTMatrixByKind q 2 (row.val - 2 * R) col
        else if row.val < 2 * R + 2 * V q then
          spernerQPPaddedKKTMatrixByKind q 3 (row.val - (2 * R + V q)) col
        else if row.val < 3 * R + 2 * V q then
          spernerQPPaddedKKTMatrixByKind q 4 (row.val - (2 * R + 2 * V q)) col
        else
          spernerQPPaddedKKTMatrixByKind q 5 (row.val - (3 * R + 2 * V q)) col) := rfl
  rw [hKind, hLocal, hNumeric]
  by_cases h₀ : row.val < R
  · simp only [h₀, if_true]
  · by_cases h₁ : row.val < 2 * R
    · simp only [h₀, h₁, if_false, if_true]
    · by_cases h₂ : row.val < 2 * R + V q
      · simp only [h₀, h₁, h₂, if_false, if_true]
      · by_cases h₃ : row.val < 2 * R + 2 * V q
        · simp only [h₀, h₁, h₂, h₃, if_false, if_true]
        · by_cases h₄ : row.val < 3 * R + 2 * V q
          · simp only [h₀, h₁, h₂, h₃, h₄, if_false, if_true]
          · simp only [h₀, h₁, h₂, h₃, h₄, if_false, if_true]

end FairDivision.FE
