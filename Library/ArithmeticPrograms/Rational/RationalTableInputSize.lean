import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Data.Fintype.BigOperators

/-! Pure binary entry count, before denominator clearing or existence.
The original declaration is moved unchanged from RationalTableInputBits. -/

set_option autoImplicit false
namespace FairDivision.FE
open scoped BigOperators

/-- The total entrywise binary size of a rational valuation table. -/
def rationalTableInputBits {n m : ℕ} (v : Fin n → Fin m → ℚ) : ℕ :=
  ∑ p : Fin n × Fin m,
    (Nat.size (v p.1 p.2).num.natAbs +
      Nat.size (v p.1 p.2).den)

/-- An empty agent type contributes no table entries or binary entry cost. -/
@[simp] theorem rationalTableInputBits_zero_agents {m : ℕ}
    (v : Fin 0 → Fin m → ℚ) : rationalTableInputBits v = 0 := by
  simp [rationalTableInputBits]

/-- With no items the table has zero entry cost even if the binary agent
header is arbitrarily large. Dimension-header costs are accounted separately. -/
@[simp] theorem rationalTableInputBits_zero_items {n : ℕ}
    (v : Fin n → Fin 0 → ℚ) : rationalTableInputBits v = 0 := by
  simp [rationalTableInputBits]

end FairDivision.FE
