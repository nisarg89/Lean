import FairDivision.Topology.OrderedIntervalPacking
import BalancedFairDivision.Addendum.ItemsThreeSlotCarrierTransport
import BalancedFairDivision.Addendum.ItemsThreeSlotFaceEquiv

/-! The rounding carrier of every full-label source face is sufficiently connected. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeSlotConnectivity

open FairDivision.Topology.NerveConnectivity
open FairDivision.Topology.OrderedIntervalPacking ItemsThreeSlotCarrierTransport ItemsThreeSlotColumns
open ItemsThreeSlotFaceEquiv ItemsThreeSlotTarget FairDivision.Topology.ConstrainedNecklace.FullLabelFaces

theorem slotCarrier_nullConnected {n m : ℕ} (hn : 2 ≤ n) (hm : n < m)
    (F : AllowedFace n) : NullConnectedSpace (n - 1) ↥(slotCarrier (m := m) F) :=
  slotCarrier_connected_of_orderIso F (slotFaceOrderIso F)
    (ordered_rounding_connected hn hm (columnLabel F) (columnLabel_count F))


end FairDivision.BF.Addendum.ItemsThreeSlotConnectivity
