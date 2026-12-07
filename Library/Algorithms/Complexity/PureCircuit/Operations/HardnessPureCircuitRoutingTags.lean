import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutLookup
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitOccurrenceOrder

/-!
# Concrete tagged routes for fanout and sink closure

The `ClosedWireTag` constructors separate old wires, occurrence leaves,
continuations, sink-NOR outputs, and the two closing NOT wires. Path lookup
assigns the input of each PURIFY or NOR gate from a finite, duplicate-free
occurrence order. The definitions here are executable finite operations;
proving that they yield the full gate-array port bijection is the next step.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- An old raw wire inside the closed tagged allocation. -/
def oldTag (u : Fin n) : C.ClosedWireTag := .inl u

/-- Dedicated copy leaf of one old gate-input occurrence. -/
def leafTag (slot : C.InputSlot) : C.ClosedWireTag :=
  .inr (.inl (slot, false))

/-- Continuation output of the PURIFY gate for this occurrence. -/
def continuationTag (slot : C.InputSlot) : C.ClosedWireTag :=
  .inr (.inl (slot, true))

/-- Output of the NOR gate which consumes an old wire's sink leaf. -/
def sinkNorTag (u : Fin n) : C.ClosedWireTag :=
  .inr (.inr (.inl u))

/-- Closing NOT input (false) and first NOT output (true). -/
def cycleTag (b : Bool) : C.ClosedWireTag :=
  .inr (.inr (.inr b))

/-- Different raw wire names remain different after tagging. -/
theorem oldTag_injective : Function.Injective C.oldTag := by
  intro u v h
  simpa [oldTag] using h

/-- Each occurrence gets a distinct copy leaf. -/
theorem leafTag_injective : Function.Injective C.leafTag := by
  intro u v h
  simpa [leafTag] using h

/-- Each occurrence gets a distinct continuation wire. -/
theorem continuationTag_injective : Function.Injective C.continuationTag := by
  intro u v h
  simpa [continuationTag] using h

/-- Different old sinks get different NOR output wires. -/
theorem sinkNorTag_injective : Function.Injective C.sinkNorTag := by
  intro u v h
  simpa [sinkNorTag] using h

/-- Old wires and PURIFY continuation wires occupy disjoint tag classes. -/
theorem oldTag_ne_continuationTag (u : Fin n) (slot : C.InputSlot) :
    C.oldTag u ≠ C.continuationTag slot := by
  simp [oldTag, continuationTag]

/-- The closing NOT output is fresh relative to every NOR output. -/
theorem cycleTag_ne_sinkNorTag (u : Fin n) :
    C.cycleTag true ≠ C.sinkNorTag u := by
  simp [cycleTag, sinkNorTag]

/-- Input of the PURIFY gate named by `slot`. The lookup searches only the
occurrence list of `slot`'s own source wire. -/
def fanoutInputTag (slot : C.InputSlot) : C.ClosedWireTag :=
  FanoutPath.inputWire (C.oldTag (C.slotWire slot)) C.continuationTag
    (C.occurrenceList (C.slotWire slot)) slot

/-- The dedicated sink left after copying a raw wire to all its consumers.
If the wire has no consumers, it is the original raw wire itself. -/
def fanoutSinkTag (u : Fin n) : C.ClosedWireTag :=
  FanoutPath.terminal (C.oldTag u) C.continuationTag
    (C.occurrenceList u)

/-- A canonical order of old wire sinks for the NOR closure comb. -/
def sinkOrder (C : PureCircuit n gates) : List (Fin n) := List.finRange n

/-- Accumulator wire read by the NOR gate named by `u`. -/
def sinkNorInputTag (u : Fin n) : C.ClosedWireTag :=
  FanoutPath.inputWire (C.cycleTag true) C.sinkNorTag
    C.sinkOrder u

/-- The NOR accumulator consumed by the final closing NOT gate. -/
def closureRootTag : C.ClosedWireTag :=
  FanoutPath.terminal (C.cycleTag true) C.sinkNorTag C.sinkOrder

/-- The fanout gate input is obtained from a successful finite lookup. -/
theorem fanoutInputTag_lookup (slot : C.InputSlot) :
    FanoutPath.lookup slot
      (FanoutPath.edges (C.oldTag (C.slotWire slot))
        C.continuationTag (C.occurrenceList (C.slotWire slot))) =
      some (C.fanoutInputTag slot) := by
  exact FanoutPath.lookup_inputWire
    (C.oldTag (C.slotWire slot)) C.continuationTag
    (C.occurrenceList (C.slotWire slot))
    (C.occurrenceList_nodup (C.slotWire slot)) slot
    ((C.mem_occurrenceList_iff (C.slotWire slot) slot).2 rfl)

/-- An edge of a wire's fanout path supplies exactly the input tag
that the occurrence-indexed PURIFY gate uses in the tagged array. -/
theorem fanoutInputTag_of_path_edge
    (u : Fin n) (slot : C.InputSlot) (input : C.ClosedWireTag)
    (hedge : (slot, input) ∈
      FanoutPath.edges (C.oldTag u) C.continuationTag
        (C.occurrenceList u)) :
    C.fanoutInputTag slot = input := by
  have hkey : slot ∈ C.occurrenceList u := by
    have hm : slot ∈
        (FanoutPath.edges (C.oldTag u) C.continuationTag
          (C.occurrenceList u)).map Prod.fst :=
      List.mem_map.mpr ⟨(slot, input), hedge, rfl⟩
    simpa [FanoutPath.edges_keys] using hm
  have hwire : C.slotWire slot = u :=
    (C.mem_occurrenceList_iff u slot).1 hkey
  have hlookup : FanoutPath.lookup slot
      (FanoutPath.edges (C.oldTag u) C.continuationTag
        (C.occurrenceList u)) = some input :=
    FanoutPath.lookup_eq_some_of_mem_nodupKeys
      slot input
      (FanoutPath.edges (C.oldTag u) C.continuationTag
        (C.occurrenceList u))
      (by simpa [FanoutPath.edges_keys] using C.occurrenceList_nodup u)
      hedge
  simp [fanoutInputTag, hwire, FanoutPath.inputWire, hlookup]

/-- Every old root and its continuation outputs have one downstream
consumer among the fanout gates or the dedicated terminal sink. -/
theorem fanout_consumer_tags_nodup (u : Fin n) :
    ((FanoutPath.edges (C.oldTag u) C.continuationTag
      (C.occurrenceList u)).map Prod.snd ++ [C.fanoutSinkTag u]).Nodup := by
  exact FanoutPath.edges_inputs_and_terminal_nodup
    (C.oldTag u) C.continuationTag (C.occurrenceList u)
    (C.occurrenceList_nodup u) C.continuationTag_injective
    (by intro slot _; exact C.oldTag_ne_continuationTag u slot)

/-- A PURIFY gate never reads its own continuation output. -/
theorem fanoutInputTag_ne_continuationTag (slot : C.InputSlot) :
    C.fanoutInputTag slot ≠ C.continuationTag slot := by
  let u := C.slotWire slot
  have hmem : slot ∈ C.occurrenceList u :=
    (C.mem_occurrenceList_iff u slot).2 rfl
  have hedge : (slot, C.fanoutInputTag slot) ∈
      FanoutPath.edges (C.oldTag u) C.continuationTag
        (C.occurrenceList u) :=
    FanoutPath.inputWire_mem_edges
      (C.oldTag u) C.continuationTag (C.occurrenceList u)
      (C.occurrenceList_nodup u) slot hmem
  exact FanoutPath.edge_input_ne_own_output
    (C.oldTag u) C.continuationTag (C.occurrenceList u)
    C.continuationTag_injective (C.occurrenceList_nodup u)
    (by intro other _; exact C.oldTag_ne_continuationTag u other)
    slot (C.fanoutInputTag slot) hedge

/-- Fanout paths rooted at different old wires use disjoint old and
continuation tags. Each occurrence belongs to exactly one source fiber. -/
theorem fanout_tag_classes_disjoint
    (u v : Fin n) (huv : u ≠ v) (w : C.ClosedWireTag)
    (huw : w ∈ C.oldTag u :: (C.occurrenceList u).map C.continuationTag)
    (hvw : w ∈ C.oldTag v :: (C.occurrenceList v).map C.continuationTag) :
    False := by
  rcases List.mem_cons.mp huw with hwu | hcu
  · rcases List.mem_cons.mp hvw with hwv | hcv
    · exact huv (C.oldTag_injective (hwu.symm.trans hwv))
    · obtain ⟨slot, _, hslot⟩ := List.mem_map.mp hcv
      exact C.oldTag_ne_continuationTag u slot
        (hwu.symm.trans hslot.symm)
  · obtain ⟨slotu, hsu, hslotu⟩ := List.mem_map.mp hcu
    rcases List.mem_cons.mp hvw with hwv | hcv
    · exact C.oldTag_ne_continuationTag v slotu
        (hwv.symm.trans hslotu.symm)
    · obtain ⟨slotv, hsv, hslotv⟩ := List.mem_map.mp hcv
      have hslots : slotu = slotv :=
        C.continuationTag_injective (hslotu.trans hslotv.symm)
      have hu : C.slotWire slotu = u :=
        (C.mem_occurrenceList_iff u slotu).1 hsu
      have hv : C.slotWire slotv = v :=
        (C.mem_occurrenceList_iff v slotv).1 hsv
      have huv' : u = v := by
        calc
          u = C.slotWire slotu := hu.symm
          _ = C.slotWire slotv := congrArg C.slotWire hslots
          _ = v := hv
      exact huv huv' 

/-- Every old wire has exactly one NOR gate in the sink order. -/
theorem sinkOrder_nodup : C.sinkOrder.Nodup := by
  exact List.nodup_finRange n

/-- The NOR gate input is also obtained from a successful finite lookup. -/
theorem sinkNorInputTag_lookup (u : Fin n) :
    FanoutPath.lookup u
      (FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder) =
      some (C.sinkNorInputTag u) := by
  exact FanoutPath.lookup_inputWire
    (C.cycleTag true) C.sinkNorTag C.sinkOrder
    C.sinkOrder_nodup u (by simp [sinkOrder])

/-- An edge of the sink path supplies precisely the accumulator
input named by the corresponding NOR gate in the tagged array. -/
theorem sinkNorInputTag_of_path_edge
    (u : Fin n) (input : C.ClosedWireTag)
    (hedge : (u, input) ∈
      FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder) :
    C.sinkNorInputTag u = input := by
  have hlookup : FanoutPath.lookup u
      (FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder) =
      some input :=
    FanoutPath.lookup_eq_some_of_mem_nodupKeys
      u input (FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder)
      (by simpa [FanoutPath.edges_keys] using C.sinkOrder_nodup)
      hedge
  simp [sinkNorInputTag, FanoutPath.inputWire, hlookup]

/-- The first NOT output and all NOR outputs have one downstream
consumer in the sink comb or the final NOT gate. -/
theorem sink_accumulator_tags_nodup :
    ((FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder).map
      Prod.snd ++ [C.closureRootTag]).Nodup := by
  exact FanoutPath.edges_inputs_and_terminal_nodup
    (C.cycleTag true) C.sinkNorTag C.sinkOrder
    C.sinkOrder_nodup C.sinkNorTag_injective
    (by intro u _; exact C.cycleTag_ne_sinkNorTag u)

/-- A sink NOR gate never reads its own output as its accumulator. -/
theorem sinkNorInputTag_ne_sinkNorTag (u : Fin n) :
    C.sinkNorInputTag u ≠ C.sinkNorTag u := by
  have hu : u ∈ C.sinkOrder := by simp [sinkOrder]
  have hedge : (u, C.sinkNorInputTag u) ∈
      FanoutPath.edges (C.cycleTag true) C.sinkNorTag C.sinkOrder :=
    FanoutPath.inputWire_mem_edges
      (C.cycleTag true) C.sinkNorTag C.sinkOrder
      C.sinkOrder_nodup u hu
  exact FanoutPath.edge_input_ne_own_output
    (C.cycleTag true) C.sinkNorTag C.sinkOrder
    C.sinkNorTag_injective C.sinkOrder_nodup
    (by intro other _; exact C.cycleTag_ne_sinkNorTag other)
    u (C.sinkNorInputTag u) hedge

end PureCircuit
end FairDivision.FE.Hardness
