import Mathlib.Logic.Encodable.Basic
import Mathlib.Order.Basic

/-!
# Computable order on encodable finite types

`Encodable.encode` is an explicit injection into natural numbers. Pulling
back the natural order gives a computable linear order on nested finite
sum, product, subtype, and `Fin` types. The FE tagged comparison rows
need this order for the generic sorted-basis scanner; no arbitrary
finite choice or noncomputable list conversion is involved.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A computable linear order induced by Mathlib's explicit encoding. -/
@[instance_reducible]
def finiteEncodingLinearOrder (T : Type*) [Encodable T] : LinearOrder T :=
  LinearOrder.lift' (Encodable.encode : T → ℕ)
    Encodable.encode_injective

end FairDivision.FE
