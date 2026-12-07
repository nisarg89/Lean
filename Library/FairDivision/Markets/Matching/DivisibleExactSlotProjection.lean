import FairDivision.Markets.Matching.DivisibleExactSlotMatrix
import FairDivision.Finite.ProjectedAllocation

/-!
# Projecting a perfect matching of exact slots to an integral allocation

Each item is assigned to the agent owning its matched slot. Because every
agent has exactly `m/n` slots, every projected allocation has that many items
per agent, including the empty instance.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The integral allocation induced by an exact-slot permutation. -/
noncomputable def divisibleSlotPermAllocation {n m : ℕ} (hdiv : n ∣ m)
    (σ : Equiv.Perm (DivisibleSlot n m)) : Allocation n m :=
  fun g => (σ.symm (divisibleItemSlotEquiv hdiv g)).1

/-- The item occupying a fixed agent slot under a perfect matching. -/
noncomputable def divisibleSlotPermItem {n m : ℕ} (hdiv : n ∣ m)
    (σ : Equiv.Perm (DivisibleSlot n m))
    (i : Fin n) (k : Fin (m / n)) : Fin m :=
  (divisibleItemSlotEquiv hdiv).symm (σ (i, k))

/-- The item occupying a slot is assigned to that slot's agent. -/
theorem divisibleSlotPermItem_owner {n m : ℕ} (hdiv : n ∣ m)
    (σ : Equiv.Perm (DivisibleSlot n m))
    (i : Fin n) (k : Fin (m / n)) :
    divisibleSlotPermAllocation hdiv σ (divisibleSlotPermItem hdiv σ i k) = i := by
  simp [divisibleSlotPermAllocation, divisibleSlotPermItem]

/-- Distinct slots of one agent receive distinct items. -/
theorem divisibleSlotPermItem_injective {n m : ℕ} (hdiv : n ∣ m)
    (σ : Equiv.Perm (DivisibleSlot n m)) (i : Fin n) :
    Function.Injective (divisibleSlotPermItem hdiv σ i) := by
  intro k l hkl
  have hs : σ (i, k) = σ (i, l) := by
    apply (divisibleItemSlotEquiv hdiv).symm.injective
    exact hkl
  exact congrArg Prod.snd (σ.injective hs)

/-- Every agent receives at least the number of her slots. -/
theorem divisibleSlotPermAllocation_lower {n m : ℕ} (hdiv : n ∣ m)
    (σ : Equiv.Perm (DivisibleSlot n m)) (i : Fin n) :
    m / n ≤ (bundle (divisibleSlotPermAllocation hdiv σ) i).card := by
  have hle : Fintype.card (Fin (m / n)) ≤
      Fintype.card {g : Fin m //
        g ∈ bundle (divisibleSlotPermAllocation hdiv σ) i} :=
    Fintype.card_le_of_injective
      (fun k => ⟨divisibleSlotPermItem hdiv σ i k,
        by
          simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
          exact divisibleSlotPermItem_owner hdiv σ i k⟩)
      (by
        intro k l hkl
        exact divisibleSlotPermItem_injective hdiv σ i
          (congrArg Subtype.val hkl))
  simpa using hle

/-- Every projected permutation allocation has exactly `m/n` items in
every bundle. -/
theorem divisibleSlotPermAllocation_exact {n m : ℕ}
    (hn : 0 < n) (hdiv : n ∣ m)
    (σ : Equiv.Perm (DivisibleSlot n m)) (i : Fin n) :
    (bundle (divisibleSlotPermAllocation hdiv σ) i).card = m / n :=
  exact_bundle_card_of_divisible hn _ hdiv
    (divisibleSlotPermAllocation_lower hdiv σ) i

/-- In particular, the projected allocation is balanced. -/
theorem divisibleSlotPermAllocation_balanced {n m : ℕ}
    (hn : 0 < n) (hdiv : n ∣ m)
    (σ : Equiv.Perm (DivisibleSlot n m)) :
    IsBalanced (divisibleSlotPermAllocation hdiv σ) := by
  intro i
  exact Or.inl (divisibleSlotPermAllocation_exact hn hdiv σ i)

/-- A projected integral allocation is feasible in the equal-mass
fractional polytope. -/
theorem divisibleSlotPermAllocation_equalMass {n m : ℕ}
    (hn : 0 < n) (hdiv : n ∣ m)
    (σ : Equiv.Perm (DivisibleSlot n m)) :
    IsEqualMassFractional (integralFractional
      (divisibleSlotPermAllocation hdiv σ)) := by
  refine ⟨integralFractional_nonneg _, integralFractional_column _, ?_⟩
  intro i
  rw [integralFractional_row,
    divisibleSlotPermAllocation_exact hn hdiv σ i]
  exact Nat.cast_div_charZero hdiv

end FairDivision.FE
