import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowKindRAM
import Mathlib.Tactic

/-!
# Dependent local-index bounds for each padded KKT row family

These inequalities turn a classified natural local index into the
finite base-row or coordinate index required by the concrete RHS and
matrix producers. Empty families are handled by the finite-row bound.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRowKindBounds

open FairDivision.FE
open SpernerQPPaddedKKTRowKindRAM
open SpernerQPPaddedKKTRowEndpointsRAM

theorem local_bounds (n m : ℕ)
    (row : Fin (spernerQPPaddedKKTRowCount n m)) :
    (paddedKind n m row.val = 0 →
      paddedLocal n m row.val < baseRows n m) ∧
    (paddedKind n m row.val = 1 →
      paddedLocal n m row.val < baseRows n m) ∧
    (paddedKind n m row.val = 2 →
      paddedLocal n m row.val < baseVars n m) ∧
    (paddedKind n m row.val = 3 →
      paddedLocal n m row.val < baseVars n m) ∧
    (paddedKind n m row.val = 4 →
      paddedLocal n m row.val < baseRows n m) ∧
    (paddedKind n m row.val = 5 →
      paddedLocal n m row.val < baseRows n m) := by
  have hrow : row.val < 4 * baseRows n m + 2 * baseVars n m := by
    simpa only [spernerQPPaddedKKTRowCount, baseRows, baseVars] using row.isLt
  by_cases h0 : row.val < baseRows n m
  · simp [paddedKind, paddedLocal, h0]
  · by_cases h1 : row.val < 2 * baseRows n m
    · simp [paddedKind, paddedLocal, h0, h1] <;> omega
    · by_cases h2 : row.val < 2 * baseRows n m + baseVars n m
      · simp [paddedKind, paddedLocal, h0, h1, h2] <;> omega
      · by_cases h3 : row.val < 2 * baseRows n m + 2 * baseVars n m
        · simp [paddedKind, paddedLocal, h0, h1, h2, h3] <;> omega
        · by_cases h4 : row.val < 3 * baseRows n m + 2 * baseVars n m
          · simp [paddedKind, paddedLocal, h0, h1, h2, h3, h4] <;> omega
          · simp [paddedKind, paddedLocal, h0, h1, h2, h3, h4] <;> omega

end FairDivision.FE.SpernerQPPaddedKKTRowKindBounds
