import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowKindRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTFinEquiv
import Mathlib.Tactic

/-!
# Uniform coefficient-index word guard

Every original row-local index is at most its absolute row code. The
padded row count is much larger than the sum of that code and both
input dimensions. Therefore the flat LP datum-count word cap already
covers every base coefficient selector index.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTEntryWordGuard

open FairDivision.FE

private def R (n m : ℕ) :=
  spernerQPPaddedKKTRowCount n m
private def S (n m : ℕ) :=
  spernerQPPaddedKKTSplitCount n m

/-- No extra query-dependent word cap is needed for the base row local
index after a flat padded-LP datum-count cap has been established. -/
theorem entry_guard_of_flat_count (n m B : ℕ)
    (hFlat : R n m * S n m + R n m + S n m < B)
    (r : Fin (spernerQPRowCount n m)) :
    n + m + SpernerQPBaseRowKindRAM.baseLocal n m r.val < B := by
  have hLocal := SpernerQPBaseRowKindRAM.baseLocal_le n m r.val
  have hr := r.isLt
  have hRows : R n m < B := by omega
  dsimp [R, spernerQPPaddedKKTRowCount,
    spernerQPRowCount] at hRows hr
  omega

end FairDivision.FE.SpernerQPPaddedKKTEntryWordGuard
