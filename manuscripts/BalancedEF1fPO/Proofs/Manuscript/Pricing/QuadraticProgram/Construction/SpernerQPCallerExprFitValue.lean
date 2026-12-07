import BalancedEF1fPO.Proofs.Manuscript.Pricing.QuadraticProgram.Construction.SpernerQPCallerPolynomialExprRAM
import Mathlib.Tactic

/-!
# Final-value consequence of bounded expression evaluation

`Fits` records every intermediate RAM word inequality. Its final
value inequality is useful when a later command multiplies the values
of two separately evaluated expression trees.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPCallerPolynomialExprRAM.NatExpr

open Lax808846Proofs.Imp

theorem value_lt_of_fits (B : ℕ) (σ : Env) (e : NatExpr)
    (h : e.Fits B σ) : e.value σ < B := by
  cases e with
  | lit n => simpa [Fits, value] using h
  | reg x => simpa [Fits, value] using h
  | add a b => exact h.2.2
  | mul a b => exact h.2.2

end FairDivision.FE.SpernerQPCallerPolynomialExprRAM.NatExpr
