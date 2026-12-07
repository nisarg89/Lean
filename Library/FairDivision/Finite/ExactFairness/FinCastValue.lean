import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card

/-! A transport adapter for equivalences implemented with the generic type
cast. Core's `Fin.val_cast` covers `Fin.cast`; this lemma covers the generic
`cast (congrArg Fin h)` emitted by `Equiv.cast`. Mathlib's existing
`Fin.cast_eq_cast'` also handles arbitrary opaque equalities between Fin
types; its source is imported explicitly for downstream numeric layouts. -/

set_option autoImplicit false

namespace FairDivision.Finite

@[simp] theorem fin_val_typeCast {a b : ℕ} (h : a = b) (i : Fin a) :
    (cast (congrArg Fin h) i).val = i.val := by
  cases h
  rfl



end FairDivision.Finite
