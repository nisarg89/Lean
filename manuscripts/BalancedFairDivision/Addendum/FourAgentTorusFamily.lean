import BalancedFairDivision.Addendum.FourAgentRankedParent
import BalancedFairDivision.Addendum.FourAgentParentQuotient
import BalancedFairDivision.Addendum.FourAgentFairFromTorus

/-! Balanced two-interval EF[1,1] for four agents at every item count. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.FourAgentTorusFamily

open FairDivision.Topology.ThreeTorusObstruction

open FairDivision FourAgentTorusAssembly FourAgentObstructionModel
open FourAgentRankedParent FourAgentTorusFamilyModel FourAgentFairFromTorus

theorem exists_four_allocation_family (m : ℕ) :
    ∃ F : C(ThreeTorus, AllocationFlagRealization m), AllocationEquivariant F := by
  obtain ⟨H, child, parent⟩ := exists_parent_cylinder m
  exact double_parent_cylinder H child parent

theorem four_agents_balanced_two_interval_ef11 {m : ℕ}
    (v : Fin 4 → Finset (Fin m) → ℝ) :
    ∃ A : Allocation 4 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A := by
  obtain ⟨F, equivariant⟩ := exists_four_allocation_family m
  exact four_agents_of_equivariant_flag v F equivariant


end FairDivision.BF.Addendum.FourAgentTorusFamily
