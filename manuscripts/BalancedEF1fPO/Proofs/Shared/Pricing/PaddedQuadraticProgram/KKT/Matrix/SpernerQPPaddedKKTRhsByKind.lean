import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowKindRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericRhs
import Mathlib.Tactic

/-!
# RHS value from the six-family machine classifier

This is the semantic contract for the costed padded-KKT RHS branch.  It
uses the same local row number that the fixed IMP+ classifier emits.


-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE

/-- The fixed six-family RHS table, after Lax upper-bound orientation. -/
def spernerQPPaddedKKTRhsByKind
    (q : SpernerQPPaddedKKTQuery) (kind «local» : ℕ) : ℚ :=
  if kind = 0 then
    spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w «local»
  else if kind = 1 then 0
  else if kind = 2 then -spernerQPLinearNumeric q.n q.m «local»
  else if kind = 3 then spernerQPLinearNumeric q.n q.m «local»
  else if kind = 4 then
    if q.maskNumeric «local» then
      -spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w «local»
    else 0
  else 0

theorem spernerQPPaddedKKTRhsByKind_correct
    (q : SpernerQPPaddedKKTQuery)
    (row : Fin (spernerQPPaddedKKTRowCount q.n q.m)) :
    spernerQPPaddedKKTRhsByKind q
      (SpernerQPPaddedKKTRowKindRAM.paddedKind q.n q.m row.val)
      (SpernerQPPaddedKKTRowKindRAM.paddedLocal q.n q.m row.val) =
        q.rhsNumeric row.val := by
  let R := spernerQPRowCount q.n q.m
  let V := q.n + (q.m + q.n)
  have hKind :
      SpernerQPPaddedKKTRowKindRAM.paddedKind q.n q.m row.val =
        (if row.val < R then 0
        else if row.val < 2 * R then 1
        else if row.val < 2 * R + V then 2
        else if row.val < 2 * R + 2 * V then 3
        else if row.val < 3 * R + 2 * V then 4
        else 5) := rfl
  have hLocal :
      SpernerQPPaddedKKTRowKindRAM.paddedLocal q.n q.m row.val =
        (if row.val < R then row.val
        else if row.val < 2 * R then row.val - R
        else if row.val < 2 * R + V then row.val - 2 * R
        else if row.val < 2 * R + 2 * V then row.val - (2 * R + V)
        else if row.val < 3 * R + 2 * V then row.val - (2 * R + 2 * V)
        else row.val - (3 * R + 2 * V)) := rfl
  have hNumeric :
      q.rhsNumeric row.val =
        (if row.val < R then
          spernerQPPaddedKKTRhsByKind q 0 row.val
        else if row.val < 2 * R then
          spernerQPPaddedKKTRhsByKind q 1 (row.val - R)
        else if row.val < 2 * R + V then
          spernerQPPaddedKKTRhsByKind q 2 (row.val - 2 * R)
        else if row.val < 2 * R + 2 * V then
          spernerQPPaddedKKTRhsByKind q 3 (row.val - (2 * R + V))
        else if row.val < 3 * R + 2 * V then
          spernerQPPaddedKKTRhsByKind q 4 (row.val - (2 * R + 2 * V))
        else
          spernerQPPaddedKKTRhsByKind q 5 (row.val - (3 * R + 2 * V))) := rfl
  rw [hKind, hLocal, hNumeric]
  by_cases h₀ : row.val < R
  · simp only [h₀, ite_true]
  · by_cases h₁ : row.val < 2 * R
    · simp only [h₀, h₁, ite_false, ite_true]
    · by_cases h₂ : row.val < 2 * R + V
      · simp only [h₀, h₁, h₂, ite_false, ite_true]
      · by_cases h₃ : row.val < 2 * R + 2 * V
        · simp only [h₀, h₁, h₂, h₃, ite_false, ite_true]
        · by_cases h₄ : row.val < 3 * R + 2 * V
          · simp only [h₀, h₁, h₂, h₃, h₄, ite_false, ite_true]
          · simp only [h₀, h₁, h₂, h₃, h₄, ite_false]

end FairDivision.FE
