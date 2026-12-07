import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutStreamingRoutes
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitRoutingTags
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitInputSlotEnumeration
import Mathlib.Tactic

/-!
# The one-pass fanout route stream is the tagged semantic circuit

The physical scan visits the explicitly enumerated gate-input ports
once. Its current-address array begins with the old raw wire names.
The scan's emitted predecessor at every port is exactly the semantic
`fanoutInputTag`, and its final current-address array is exactly the
semantic fanout sink array. This supplies the correctness invariant
for filling those two physical tables.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The complete gate-major streaming fanout pass in tagged names. -/
def fanoutRouteStream :
    List (C.InputSlot × C.ClosedWireTag) × (Fin n → C.ClosedWireTag) :=
  FanoutStreamingRoutes.scan C.slotWire C.continuationTag
    C.oldTag C.allInputSlots

/-- The physical stream restricted to one old wire is precisely that
wire's semantic PURIFY-comb path. -/
theorem fanoutRouteStream_edges (u : Fin n) :
    (C.fanoutRouteStream.1.filter
      (fun pair => decide (C.slotWire pair.1 = u))) =
      FanoutPath.edges (C.oldTag u) C.continuationTag
        (C.occurrenceList u) := by
  exact FanoutStreamingRoutes.scan_edges
    C.slotWire C.continuationTag C.allInputSlots C.oldTag u

/-- Every emitted predecessor equals the exact tagged input of its
occurrence's PURIFY gate. -/
theorem fanoutRouteStream_input
    (slot : C.InputSlot) (input : C.ClosedWireTag)
    (hmem : (slot, input) ∈ C.fanoutRouteStream.1) :
    C.fanoutInputTag slot = input := by
  have hfiltered : (slot, input) ∈
      (C.fanoutRouteStream.1.filter
        (fun pair => decide (C.slotWire pair.1 = C.slotWire slot))) := by
    exact List.mem_filter.mpr ⟨hmem, by simp⟩
  rw [C.fanoutRouteStream_edges] at hfiltered
  exact C.fanoutInputTag_of_path_edge
    (C.slotWire slot) slot input hfiltered

/-- No occurrence is omitted and the physical stream has exactly the
shared gate-major slot order used by `slotCode`. -/
theorem fanoutRouteStream_keys :
    C.fanoutRouteStream.1.map Prod.fst = C.allInputSlots :=
  FanoutStreamingRoutes.scan_keys
    C.slotWire C.continuationTag C.allInputSlots C.oldTag

/-- The complete emitted pair table is exactly the semantic input
table in the same explicit slot-address order. -/
theorem fanoutRouteStream_table :
    C.fanoutRouteStream.1 = C.allInputSlots.map
      (fun slot => (slot, C.fanoutInputTag slot)) := by
  calc
    C.fanoutRouteStream.1 = C.fanoutRouteStream.1.map id :=
      (List.map_id _).symm
    _ = C.fanoutRouteStream.1.map
        (fun pair => (pair.1, C.fanoutInputTag pair.1)) := by
      apply List.map_congr_left
      intro pair hpair
      apply Prod.ext
      · rfl
      · exact (C.fanoutRouteStream_input pair.1 pair.2 hpair).symm
    _ = (C.fanoutRouteStream.1.map Prod.fst).map
        (fun slot => (slot, C.fanoutInputTag slot)) := by
      simp only [List.map_map]
      rfl
    _ = C.allInputSlots.map
        (fun slot => (slot, C.fanoutInputTag slot)) := by
      rw [C.fanoutRouteStream_keys]

/-- Final physical continuation addresses are the semantic sinks,
including old wires with zero consumers. -/
theorem fanoutRouteStream_sink (u : Fin n) :
    C.fanoutRouteStream.2 u = C.fanoutSinkTag u := by
  exact FanoutStreamingRoutes.scan_terminal
    C.slotWire C.continuationTag C.allInputSlots C.oldTag u

/-- The pass spends one physical iteration per raw input port. -/
theorem fanoutRouteStream_length :
    C.fanoutRouteStream.1.length = C.fanoutSlotCount := by
  rw [← C.allInputSlots_length]
  exact FanoutStreamingRoutes.scan_length
    C.slotWire C.continuationTag C.allInputSlots C.oldTag

end PureCircuit
end FairDivision.FE.Hardness
