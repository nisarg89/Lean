import FairDivision.Cake.NecklaceItemOverlaps.AffineCells
import BalancedFairDivision.Addendum.SmallThreeRoundingWeights

/-! Left and right endpoints are affine in the mean of a grid face. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeMeanEndpoints

open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Cake.NecklaceItemOverlaps FairDivision.Cake.NecklaceItemOverlaps.AffineCells
open SmallThreeGridModel SmallThreeRoundingWeights
open scoped BigOperators

theorem facePoint_prefix {m : ℕ} (hm : 0 < m) (F : GridFace m) (stop : ℕ) :
    slotPrefix m (facePoint hm F) stop =
      (∑ k ∈ F.val, slotPrefix m (gridPoint hm k) stop) / F.val.card := by
  let total (k : GridVertex m) (c : Slot 3) :=
    if c.val < stop then ∑ s : Fin 3, (gridPoint hm k).val (s, c) else 0
  have meanSlot (c : Slot 3) :
      (if c.val < stop then ∑ s : Fin 3, (facePoint hm F).val (s, c) else 0) =
        (∑ k ∈ F.val, total k c) / F.val.card := by
    change (if c.val < stop then
      ∑ s : Fin 3, (∑ k ∈ F.val, (gridPoint hm k).val (s, c)) / F.val.card else 0) = _
    by_cases before : c.val < stop
    · simp only [before, ite_true, total]
      rw [← Finset.sum_div, Finset.sum_comm]
    · simp [before, total]
  unfold slotPrefix
  simp_rw [meanSlot, ← Finset.sum_div]
  rw [← mul_div_assoc, Finset.sum_comm, Finset.mul_sum]

theorem facePoint_endpoint {m : ℕ} (hm : 0 < m) (F : GridFace m) (s : Fin 3)
    (c : Slot 3) (side : Bool) :
    endpoint m (facePoint hm F) s c side =
      (∑ k ∈ F.val, endpoint m (gridPoint hm k) s c side) / F.val.card := by
  simp only [endpoint, facePoint_prefix hm F c.val]
  cases side
  · simp
  · simp only [ite_true]
    change (∑ k ∈ F.val, slotPrefix m (gridPoint hm k) c.val) / F.val.card +
        (m : ℝ) * ((∑ k ∈ F.val, (gridPoint hm k).val (s, c)) / F.val.card) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← mul_div_assoc, add_div]


end FairDivision.BF.Addendum.SmallThreeMeanEndpoints
