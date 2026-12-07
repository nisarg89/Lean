import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Product-denominator scaling data

The two data declarations and denominator-positivity proof are moved
unchanged from `FixedAgentProductScaling`. The search and guarantee
transport facade imports this module and retains its original API.
-/

set_option autoImplicit false

namespace FairDivision.FE

open scoped BigOperators

/-- The product of all positive input-entry denominators. -/
def fixedAgentProductDenominator {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : ℕ :=
  ∏ p : Fin n × Fin m, (v p.1 p.2).den

/-- The product denominator is positive even for the empty table. -/
theorem fixedAgentProductDenominator_pos {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    0 < fixedAgentProductDenominator v := by
  unfold fixedAgentProductDenominator
  apply Finset.prod_pos
  intro p _
  exact (v p.1 p.2).den_pos

/-- Uniformly scale the rational input by the product denominator. -/
def fixedAgentProductScaledValues {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : Fin n → Fin m → ℚ :=
  fun i g => (fixedAgentProductDenominator v : ℚ) * v i g

end FairDivision.FE
