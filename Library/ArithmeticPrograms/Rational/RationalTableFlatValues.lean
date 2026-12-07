import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Rat.Defs

/-! Pure row-major rational table indexing, separated from the product
scaling algorithm. The declaration is moved unchanged from its former
FixedAgentProductScaleFEAdapter home. -/

set_option autoImplicit false
namespace FairDivision.FE

/-- The row-major rational valuation vector read by the physical loader. -/
def fixedAgentFlatRationalValues {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : Fin (n * m) → ℚ :=
  fun t =>
    let p : Fin n × Fin m := finProdFinEquiv.symm t
    v p.1 p.2

end FairDivision.FE
