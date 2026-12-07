import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Encodable.Basic
import Mathlib.Order.Basic

/-!
# Deterministic finite indexing by an injective code

`Fintype.equivFin` chooses an arbitrary enumeration and is therefore
noncomputable. For finite market role types carrying a concrete `Encodable`
instance, we instead sort all elements by their injective natural code.
The resulting list and equivalence are deterministic and computable. This is
a generic mathematical bridge; an FP certificate must still bound the cost
of materializing the list and looking up its entries.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Canonical list of a finite encodable type, ordered by its natural code. -/
def encodedFiniteList (α : Type*) [Fintype α] [Encodable α] : List α := by
  letI : DecidableEq α := Encodable.decidableEqOfEncodable α
  letI : LinearOrder α :=
    LinearOrder.lift' (Encodable.encode : α → ℕ)
      Encodable.encode_injective
  exact Finset.univ.sort (· ≤ ·)

/-- Every finite element occurs exactly once in the code-sorted list. -/
theorem encodedFiniteList_nodup (α : Type*)
    [Fintype α] [Encodable α] :
    (encodedFiniteList α).Nodup := by
  letI : DecidableEq α := Encodable.decidableEqOfEncodable α
  letI : LinearOrder α :=
    LinearOrder.lift' (Encodable.encode : α → ℕ)
      Encodable.encode_injective
  exact Finset.sort_nodup (Finset.univ : Finset α) (· ≤ ·)

/-- The code-sorted list enumerates the entire finite type. -/
theorem encodedFiniteList_mem (α : Type*)
    [Fintype α] [Encodable α] (x : α) :
    x ∈ encodedFiniteList α := by
  letI : DecidableEq α := Encodable.decidableEqOfEncodable α
  letI : LinearOrder α :=
    LinearOrder.lift' (Encodable.encode : α → ℕ)
      Encodable.encode_injective
  exact (Finset.mem_sort (s := (Finset.univ : Finset α))
    (r := (· ≤ ·))).2 (Finset.mem_univ x)

/-- The list has the finite type's exact cardinality. -/
theorem encodedFiniteList_length (α : Type*)
    [Fintype α] [Encodable α] :
    (encodedFiniteList α).length = Fintype.card α := by
  letI : DecidableEq α := Encodable.decidableEqOfEncodable α
  letI : LinearOrder α :=
    LinearOrder.lift' (Encodable.encode : α → ℕ)
      Encodable.encode_injective
  exact (Finset.univ : Finset α).length_sort (· ≤ ·)

/-- Computable equivalence between a finite encodable type and its
contiguous numeric index range. -/
def encodedFiniteEquivFin (α : Type*)
    [Fintype α] [Encodable α] :
    α ≃ Fin (Fintype.card α) := by
  letI : DecidableEq α := Encodable.decidableEqOfEncodable α
  exact (List.Nodup.getEquivOfForallMemList
    (encodedFiniteList α)
    (encodedFiniteList_nodup α)
    (encodedFiniteList_mem α)).symm.trans
      (finCongr (encodedFiniteList_length α))

/-- Looking up an index in the sorted list is the inverse index map. -/
theorem encodedFiniteEquivFin_symm_apply
    (α : Type*) [Fintype α] [Encodable α]
    (i : Fin (Fintype.card α)) :
    (encodedFiniteEquivFin α).symm i =
      (encodedFiniteList α).get
        (Fin.cast (encodedFiniteList_length α).symm i) := by
  rfl

end FairDivision.FE
