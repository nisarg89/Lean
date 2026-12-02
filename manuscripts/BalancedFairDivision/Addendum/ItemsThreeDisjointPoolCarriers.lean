import BalancedFairDivision.Addendum.ItemsThreeSlotCarrierFill
import BalancedFairDivision.Addendum.ItemsThreeSlotConnectivity
import BalancedFairDivision.Addendum.ItemsThreeSlotPools

/-! Project the equivariant slot rounding to continuous pool maps with common stock bounds. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeDisjointPoolCarriers

open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Topology.EquivariantCarrier ItemsThreeModel FairDivision.Topology.FiniteOrderComplex ItemsThreeSlotConnectivity
open ItemsThreeSlotPools
open scoped BigOperators

theorem exists_disjoint_pool_carriers {n m : ℕ} (hn : 2 ≤ n) (hm : n < m) :
    ∃ row : Fin n → C(slice n, OrderPoint (Pool m (upperSize n m - 1))),
      (∀ (perm : Equiv.Perm (Fin n)) (point : slice n) position,
        row (perm position) ⟨relabel perm point.val, relabel_mem_slice perm point.property⟩ =
          row position point) ∧
      ∀ point : slice n,
        ∃ (face : Fin n → OrderFace (Pool m (upperSize n m - 1)))
          (top : Fin n → Pool m (upperSize n m - 1)),
          (∀ s, row s point ∈ orderCarrier (face s) ∧ top s ∈ (face s).val ∧
            ∀ p ∈ (face s).val, p ≤ top s) ∧
          (∀ s t, s ≠ t → Disjoint (top s).val.1 (top t).val.1) ∧
          (∑ s, ((top s).val.2 : ℕ)) ≤ n * upperSize n m - m := by
  obtain ⟨round, _, equivariance⟩ := exists_carried_slot_rounding (m := m) (by omega : 0 < n)
    (slotCarrier_nullConnected hn hm)
  refine ⟨fun position => (poolRow position).comp round, ?_, ?_⟩
  · intro perm point position
    change poolRow (perm position) (round _) = poolRow position (round point)
    rw [equivariance perm point, poolRow_relabel]
  · intro point
    exact poolRows_have_carriers (round point)


end FairDivision.BF.Addendum.ItemsThreeDisjointPoolCarriers
