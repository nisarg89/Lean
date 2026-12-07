import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTSelectedFullPolynomialDenBits
import Mathlib.Tactic

/-!
# KKT denominator budget parameterized by binary input height

The selected-KKT budget uses only the binary size of its numeric Height
argument. Writing that size as an independent parameter is needed when
Hsearch is bounded after epsilon selection.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPKKTFullBudgetByBits

open FairDivision.FE

/-- Exactly the existing full selected-KKT budget, with `H.size`
replaced by an explicit bit-height parameter. -/
def budgetByBits (n m l : ℕ) : ℕ :=
  let c := spernerQPVarCount n m + spernerQPRowCount n m
  4 * (2 + (c + c) * ((c + c) +
    (1 + (spernerQPKKTEntryPolynomial n m + 1) *
      (4 + 6 * l))))

theorem fullBudget_eq_byBits (n m H : ℕ) :
    spernerQPKKTSelectedFullPolynomialDenBitBudget n m H =
      budgetByBits n m H.size := by
  rfl

theorem fullBudget_le_byBits (n m H l : ℕ)
    (hbits : H.size ≤ l) :
    spernerQPKKTSelectedFullPolynomialDenBitBudget n m H ≤
      budgetByBits n m l := by
  rw [fullBudget_eq_byBits]
  dsimp [budgetByBits]
  gcongr

end FairDivision.FE.SpernerQPKKTFullBudgetByBits
