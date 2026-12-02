import FairDivision.Topology.OrderedIntervalPacking.FixedMinimum
import BalancedFairDivision.Addendum.ItemsThreeSlotAction

/-! Identify each face's order-complex realization with its ambient carrier. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeSlotCarrierTransport

open ItemsThreeSlotTarget FairDivision.Topology.ConstrainedNecklace.FullLabelFaces FairDivision.Topology.FiniteOrderComplex ItemsThreeSlotAction
open FairDivision.Topology.OrderedIntervalPacking.FixedMinimum FairDivision.Topology.OrderedIntervalPacking.Spec
open FairDivision.Topology.NerveConnectivity

noncomputable def slotCarrierHomeomorph {n m : ℕ} (F : AllowedFace n)
    [Nonempty (SlotFaceTarget m F)] :
    OrderPoint (SlotFaceTarget m F) ≃ₜ ↥(slotCarrier (m := m) F) := by
  let good (v : SlotTarget n m) := facePacking F.val v.val
  let repackage : simplicialRealization (constrainedComplex good) ≃ₜ ↥(slotCarrier (m := m) F) :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact (restrictedOrderHomeomorph good).trans repackage

theorem slotCarrier_connected_of_orderIso {W : Type*} [Fintype W] [Preorder W]
    {n m k : ℕ} (F : AllowedFace n) (e : SlotFaceTarget m F ≃o W)
    (h : NullConnectedSpace k (OrderPoint W)) :
    NullConnectedSpace k ↥(slotCarrier (m := m) F) := by
  have hasVertex : Nonempty (SlotFaceTarget m F) := by
    obtain ⟨point⟩ := h.1
    obtain ⟨vertex, _⟩ := FairDivision.Topology.finiteSimplexSupport_nonempty point.val
    exact ⟨e.symm vertex⟩
  letI : Nonempty (SlotFaceTarget m F) := hasVertex
  let transport := (poolPointOrderIso e.symm).trans (slotCarrierHomeomorph F)
  exact NullConnectedSpace.ofHomotopyEquiv transport.toHomotopyEquiv h


end FairDivision.BF.Addendum.ItemsThreeSlotCarrierTransport
