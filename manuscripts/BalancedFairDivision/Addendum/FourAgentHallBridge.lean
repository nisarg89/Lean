import BalancedFairDivision.Addendum.FourAgentObstructionModel
import FairDivision.Topology.ThreeTorusObstruction.Action
import BalancedFairDivision.Addendum.SmallAgentFlag

/-! Compare four position scores and the three signed-axis coordinates. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.FourAgentFairFromTorus

open FairDivision FourAgentTorusAssembly FourAgentObstructionModel
open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open FairDivision.Topology.ThreeTorusObstruction (leftAction rightAction parentAction)

theorem differenceCoordinates_continuous : Continuous differenceCoordinates := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (((continuous_apply 0).add (continuous_apply 1)).sub (continuous_apply 2)).sub
      (continuous_apply 3)
  · exact (continuous_apply 0).sub (continuous_apply 1)
  · exact (continuous_apply 2).sub (continuous_apply 3)

theorem differenceCoordinates_eq_zero {v : Fin 4 → ℝ} (hsum : ∑ i, v i = 0)
    (h : differenceCoordinates v = 0) : v = 0 := by
  have ha : v 0 + v 1 - v 2 - v 3 = 0 := congrFun h 0
  have hb : v 0 - v 1 = 0 := congrFun h 1
  have hc : v 2 - v 3 = 0 := congrFun h 2
  rw [Fin.sum_univ_four] at hsum
  have h0 : v 0 = 0 := by linarith
  have h1 : v 1 = 0 := by linarith
  have h2 : v 2 = 0 := by linarith
  have h3 : v 3 = 0 := by linarith
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem left_idx_zero : leftPermutation.symm 0 = 1 := by decide
private theorem left_idx_one : leftPermutation.symm 1 = 0 := by decide
private theorem left_idx_two : leftPermutation.symm 2 = 2 := by decide
private theorem left_idx_three : leftPermutation.symm 3 = 3 := by decide

theorem differenceCoordinates_left (v : Fin 4 → ℝ) :
    differenceCoordinates (fun s => v (leftPermutation.symm s)) =
      leftAction (differenceCoordinates v) := by
  funext j
  fin_cases j
  · change v (leftPermutation.symm 0) + v (leftPermutation.symm 1) -
      v (leftPermutation.symm 2) - v (leftPermutation.symm 3) = v 0 + v 1 - v 2 - v 3
    rw [left_idx_zero, left_idx_one, left_idx_two, left_idx_three, add_comm (v 1)]
  · change v (leftPermutation.symm 0) - v (leftPermutation.symm 1) = -(v 0 - v 1)
    rw [left_idx_zero, left_idx_one]
    ring
  · change v (leftPermutation.symm 2) - v (leftPermutation.symm 3) = v 2 - v 3
    rw [left_idx_two, left_idx_three]

private theorem right_idx_zero : rightPermutation.symm 0 = 0 := by decide
private theorem right_idx_one : rightPermutation.symm 1 = 1 := by decide
private theorem right_idx_two : rightPermutation.symm 2 = 3 := by decide
private theorem right_idx_three : rightPermutation.symm 3 = 2 := by decide

theorem differenceCoordinates_right (v : Fin 4 → ℝ) :
    differenceCoordinates (fun s => v (rightPermutation.symm s)) =
      rightAction (differenceCoordinates v) := by
  funext j
  fin_cases j
  · change v (rightPermutation.symm 0) + v (rightPermutation.symm 1) -
      v (rightPermutation.symm 2) - v (rightPermutation.symm 3) = v 0 + v 1 - v 2 - v 3
    rw [right_idx_zero, right_idx_one, right_idx_two, right_idx_three]
    ring
  · change v (rightPermutation.symm 0) - v (rightPermutation.symm 1) = v 0 - v 1
    rw [right_idx_zero, right_idx_one]
  · change v (rightPermutation.symm 2) - v (rightPermutation.symm 3) = -(v 2 - v 3)
    rw [right_idx_two, right_idx_three]
    ring

private theorem parent_idx_zero : parentPermutation.symm 0 = 2 := by decide
private theorem parent_idx_one : parentPermutation.symm 1 = 3 := by decide
private theorem parent_idx_two : parentPermutation.symm 2 = 0 := by decide
private theorem parent_idx_three : parentPermutation.symm 3 = 1 := by decide

theorem differenceCoordinates_parent (v : Fin 4 → ℝ) :
    differenceCoordinates (fun s => v (parentPermutation.symm s)) =
      parentAction (differenceCoordinates v) := by
  funext j
  fin_cases j
  · change v (parentPermutation.symm 0) + v (parentPermutation.symm 1) -
      v (parentPermutation.symm 2) - v (parentPermutation.symm 3) = -(v 0 + v 1 - v 2 - v 3)
    rw [parent_idx_zero, parent_idx_one, parent_idx_two, parent_idx_three]
    ring
  · change v (parentPermutation.symm 0) - v (parentPermutation.symm 1) = v 2 - v 3
    rw [parent_idx_zero, parent_idx_one]
  · change v (parentPermutation.symm 2) - v (parentPermutation.symm 3) = v 0 - v 1
    rw [parent_idx_two, parent_idx_three]

theorem flagPoint_of_fourAgent {m : ℕ} (x : AllocationFlagRealization m) :
    x.1 ∈ simplicialRealization (SmallAgentFlag.smallAllocationComplex 4 m) := by
  change _ ∧ _ ∧ _
  refine ⟨finiteSimplexSupport_nonempty x.1, ?_, ?_⟩
  · intro A hA
    exact x.2.1 A ((mem_finiteSimplexSupport_iff _ _).1 hA)
  · intro A hA B hB
    exact x.2.2 A B ((mem_finiteSimplexSupport_iff _ _).1 hA)
      ((mem_finiteSimplexSupport_iff _ _).1 hB)

end FairDivision.BF.Addendum.FourAgentFairFromTorus
