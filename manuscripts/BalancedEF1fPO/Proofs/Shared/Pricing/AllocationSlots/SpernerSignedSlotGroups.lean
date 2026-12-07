import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotFlow
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSlotPrefixUpper

/-!
# Agent-and-sign groups in the manuscript's signed-slot flow

The integral slot assignment separates into the positive- and negative-price
items of each agent. Within each group, slot ranks are injective because
unit slot capacities are part of flow feasibility. These facts let the
already checked prefix maxima bound each sign's rank-weighted score.

The stated finite-group facts have a focused Lean build and axiom audit.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Items sent to one agent and one selected-price sign. -/
def spernerSignedSlotItems {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (i : Fin n) (b : Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun g => (S.slot g).1 = i ∧ (S.slot g).2.1 = b)

/-- Every item in a signed slot group belongs to that agent's bundle. -/
theorem spernerSignedSlotItems_subset_bundle {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (i : Fin n) (b : Bool) :
    spernerSignedSlotItems S i b ⊆ bundle S.allocation i := by
  intro g hg
  have hi := (Finset.mem_filter.mp hg).2.1
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hi

/-- Unit slot capacities imply distinct ranks within each fixed agent/sign
group. -/
theorem spernerSignedSlotRank_injOn {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (p : Fin m → ℚ)
    (hS : S.Feasible p)
    (i : Fin n) (b : Bool) :
    ((spernerSignedSlotItems S i b : Finset (Fin m)) : Set (Fin m)).InjOn
      (fun g => (S.slot g).2.2) := by
  intro g hg h hh hrank
  have hgi : (S.slot g).1 = i := (Finset.mem_filter.mp hg).2.1
  have hhi : (S.slot h).1 = i := (Finset.mem_filter.mp hh).2.1
  have hgb : (S.slot g).2.1 = b := (Finset.mem_filter.mp hg).2.2
  have hhb : (S.slot h).2.1 = b := (Finset.mem_filter.mp hh).2.2
  apply hS.1
  apply Prod.ext
  · exact hgi.trans hhi.symm
  · apply Prod.ext
    · exact hgb.trans hhb.symm
    · exact hrank


/-- The manuscript's signed-slot magnitude is the ordinary absolute price
after embedding the rational query data into reals. -/
theorem spernerSignedMagnitude_cast_abs {m : ℕ}
    (p : Fin m → ℚ) (g : Fin m) :
    (spernerSignedMagnitude p g : ℝ) = |(p g : ℝ)| := by
  by_cases hp : 0 ≤ p g
  · have hpr : (0 : ℝ) ≤ (p g : ℝ) := by exact_mod_cast hp
    simp [spernerSignedMagnitude, spernerPriceSign, hp,
      abs_of_nonneg hpr]
  · have hneg : p g < 0 := lt_of_not_ge hp
    have hnegr : (p g : ℝ) < 0 := by exact_mod_cast hneg
    simp [spernerSignedMagnitude, spernerPriceSign, hp,
      abs_of_neg hnegr]


/-- A signed group fits into its agent's available `0,...,m/n` ranks. -/
theorem spernerSignedSlotItems_card_le {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (p : Fin m → ℚ) (hS : S.Feasible p)
    (i : Fin n) (b : Bool) :
    (spernerSignedSlotItems S i b).card ≤ m / n + 1 := by
  have hsub := spernerSignedSlotItems_subset_bundle S i b
  have hcard := Finset.card_le_card hsub
  have hupper : upperSize n m ≤ m / n + 1 := by
    unfold upperSize
    split_ifs <;> omega
  rcases hS.2.2 i with hsmall | hlarge
  · omega
  · omega

end FairDivision.FE
