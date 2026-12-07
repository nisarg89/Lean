import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPRhsNumeric
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowKindRAM
import Mathlib.Tactic

/-!
# Numeric FE upper RHS after row-family classification

The first family is the valuation-dependent dual row. Four lower/upper
bound families have `M₀` as their Lax upper RHS; the remaining three have
zero. This is the value contract for the costed RHS case selector.


-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE

open SpernerQPBaseRowKindRAM
open Lax109476Proofs.RamMatrixStorage

/-- The value selected by the eight base row-kind branches. -/
def spernerQPBaseUpperRhsByKind {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (kind «local» : ℕ) : ℚ :=
  if kind = 0 then
    -((rho + (1 - (n : ℚ) * rho) *
        (List.ofFn w).getD («local» / m) 0) *
      (flatten v).getD «local» 0)
  else if kind = 1 ∨ kind = 2 ∨ kind = 3 ∨
      kind = 4 ∨ kind = 6 then M₀
  else 0

/-- The constant branch chosen by the machine has the pure row value. -/
theorem spernerQPBaseUpperRhsByKind_bound {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (k «local» : ℕ)
    (hk : 1 ≤ k ∧ k ≤ 7) :
    spernerQPBaseUpperRhsByKind v rho M₀ w k «local» =
      if k < 5 ∨ k = 6 then M₀ else 0 := by
  unfold spernerQPBaseUpperRhsByKind
  split_ifs <;> simp_all <;> omega

theorem spernerQPBaseUpperRhsByKind_correct {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (r : ℕ)
    (hr : r < spernerQPRowCount n m) :
    spernerQPBaseUpperRhsByKind v rho M₀ w
        (baseKind n m r) (baseLocal n m r) =
      spernerQPBaseUpperRhsNumeric v rho M₀ w r := by
  unfold spernerQPBaseUpperRhsByKind
    spernerQPBaseUpperRhsNumeric baseKind baseLocal
    e6 e5 e4 e3 e2 e1 e0
  split_ifs <;> simp_all [spernerQPRowCount] <;> omega

end FairDivision.FE
