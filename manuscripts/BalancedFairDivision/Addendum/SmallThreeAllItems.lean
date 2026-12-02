import BalancedFairDivision.Addendum.SmallAgentBaseCases
import BalancedFairDivision.Addendum.SmallThreeCarrierMap
import BalancedFairDivision.Addendum.SmallThreeCarrierTopology
import BalancedFairDivision.Addendum.SmallThreeExceptionalGeometry
import BalancedFairDivision.Addendum.SmallThreeMatching
import BalancedFairDivision.Addendum.SmallThreeRoundingBase

/-! Balanced two-interval EF[1,1] for three agents at every item count. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeAllItems

open FairDivision FairDivision.Topology.NerveConnectivity
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open SmallAgentFlag SmallThreeCarrierMap SmallThreeCarrierTopology SmallThreeExceptionalGeometry
open SmallThreeGridModel SmallThreeMatching SmallThreeRoundingAction SmallThreeRoundingBase

theorem roundingCarrier_nullConnected {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    NullConnectedSpace 1 ↥(roundingCarrier hm F) := by
  refine roundingCarrier_nullConnected_of_base hm F (baseComplex hm F) (fun _ => Iff.rfl)
    (base_connected_zero hm F) (base_connected_one hm F) ?_
  intro exceptional
  obtain ⟨A, balanced, connected, close⟩ := roundingFace_exceptionalCone hm F exceptional
  exact ⟨A, ⟨balanced, connected⟩, close⟩

theorem exists_equivariant_allocation_map {m : ℕ} (hm : 0 < m) :
    ∃ f : C(↥(slice 3), FlagPoint 3 m),
      ∀ (p : Equiv.Perm (Fin 3)) (x : slice 3),
        (f ⟨relabel p x.val, relabel_mem_slice p x.property⟩).val =
          relabelWeights p (f x).val :=
  exists_equivariant_allocation_map_of_connected hm (roundingCarrier_nullConnected hm)

theorem three_agents_all_m (m : ℕ) (v : Fin 3 → Finset (Fin m) → ℝ) :
    ∃ A : Allocation 3 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A := by
  rcases Nat.eq_zero_or_pos m with empty | positive
  · exact SmallAgentBaseCases.of_items_le_agents (by decide)
      (show m ≤ 3 from empty ▸ Nat.zero_le 3) v
  · obtain ⟨f, equivariant⟩ := exists_equivariant_allocation_map positive
    exact three_agents_from_equivariant_flag_map v f equivariant

end FairDivision.BF.Addendum.SmallThreeAllItems
