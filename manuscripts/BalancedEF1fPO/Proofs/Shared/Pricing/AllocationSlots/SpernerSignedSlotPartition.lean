import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotGroups

/-!
# Finite fiber partition of the signed-slot flow

Mathlib's `Finset.sum_fiberwise` groups every item by the agent and sign of its
assigned slot. This is a bookkeeping step in the manuscript's equality
between the flow objective and its signed prefix potential.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every item sum splits exactly by its assigned agent and sign class. -/
theorem spernerSignedSlot_sum_by_group {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (f : Fin m → ℝ) :
    (∑ g : Fin m, f g) =
      ∑ j : Fin n × Bool,
        ∑ g ∈ spernerSignedSlotItems S j.1 j.2, f g := by
  classical
  calc
    (∑ g : Fin m, f g) =
        ∑ j : Fin n × Bool,
          ∑ g : Fin m with
            ((S.slot g).1, (S.slot g).2.1) = j, f g :=
      (Finset.sum_fiberwise (Finset.univ : Finset (Fin m))
        (fun g => ((S.slot g).1, (S.slot g).2.1)) f).symm
    _ = ∑ j : Fin n × Bool,
          ∑ g ∈ spernerSignedSlotItems S j.1 j.2, f g := by
      apply Finset.sum_congr rfl
      rintro ⟨i, b⟩ _
      simp [spernerSignedSlotItems, Prod.mk.injEq]

end FairDivision.FE
