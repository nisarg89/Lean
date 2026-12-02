import FairDivision.Topology.ThreeTorusObstruction
import BalancedFairDivision.Addendum.FourAgentHallBridge
import BalancedFairDivision.Addendum.SmallAgentHallMap

/-! Recover a fair allocation from an equivariant four-agent flag map. -/

set_option autoImplicit false

open scoped Topology

namespace FairDivision.BF.Addendum.FourAgentFairFromTorus

open FairDivision.Topology.ThreeTorusObstruction

open FairDivision FourAgentTorusAssembly FourAgentObstructionModel
open SmallAgentHallMap SmallAgentFlag

/-- The torus composition gives a fair allocation for any number of items. -/
theorem four_agents_of_equivariant_flag {m : ℕ} (v : Fin 4 → Finset (Fin m) → ℝ)
    (f : C(ThreeTorus, AllocationFlagRealization m)) (hf : AllocationEquivariant f) :
    ∃ A : Allocation 4 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A := by
  let flags : C(ThreeTorus, FlagPoint 4 m) :=
    ⟨fun x => ⟨(f x).1, flagPoint_of_fourAgent (f x)⟩,
      (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  let score : C(ThreeTorus, Fin 3 → ℝ) :=
    ⟨fun x => differenceCoordinates (hallScore v (flags x)),
      differenceCoordinates_continuous.comp ((hallScore_continuous v).comp flags.continuous)⟩
  have hRelabel (p : Equiv.Perm (Fin 4)) (x y : ThreeTorus)
      (h : (f y).1 = FourAgentTorusAssembly.relabelWeights
        (FourAgentTorusAssembly.relabelAllocation p) (f x).1) :
      hallScore v (flags y) = fun s => hallScore v (flags x) (p.symm s) := by
    apply hallScore_relabel v p (flags x) (flags y)
    apply Subtype.ext
    exact congrArg Subtype.val h
  obtain ⟨x, hx⟩ := torus_equivariant_zero score
    (fun x => by
      change differenceCoordinates (hallScore v (flags (leftShift x))) = _
      rw [hRelabel leftPermutation x (leftShift x) (hf.1 x), differenceCoordinates_left]
      rfl)
    (fun x => by
      change differenceCoordinates (hallScore v (flags (rightShift x))) = _
      rw [hRelabel rightPermutation x (rightShift x) (hf.2.1 x), differenceCoordinates_right]
      rfl)
    (fun x => by
      change differenceCoordinates (hallScore v (flags (parentShift x))) = _
      rw [hRelabel parentPermutation x (parentShift x) (hf.2.2 x), differenceCoordinates_parent]
      rfl)
  apply exists_fair_of_hallScore_zero (by decide : 0 < 4) v (flags x)
  exact differenceCoordinates_eq_zero (hallScore_sum_zero (by decide) v (flags x)) hx

end FairDivision.BF.Addendum.FourAgentFairFromTorus
