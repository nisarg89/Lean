import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutMapsAndRoutesRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutRawRowsRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPurifyRowsRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutSinkRowsRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutClosingRowsRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedSizeBudget
import Mathlib.Tactic

/-!
# Complete physical fanout and sink-closure descriptor producer

One fixed command constructs all slot maps and predecessor/sink banks,
writes every rewired raw row, appends every PURIFY row, consumes every
terminal sink with its NOR accumulator, and writes both closing NOT
rows.  Its only initialized data premise is the original raw descriptor
bank. All other array premises are capacities or empty closed prefixes.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutPhysicalDescriptorsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerGateDescriptorRAM
open PureCircuitFanoutClosedStoreRAM
open PureCircuitFanoutMapsAndRoutesRAM
open PureCircuitFanoutRawRowsRAM
open PureCircuitFanoutPurifyRowsRAM
open PureCircuitFanoutSinkRowsRAM
open PureCircuitFanoutClosingRowsRAM

def produceClosedDescriptors : Com :=
  .seq produceFanoutMapsAndRoutes
    (.seq emitAllRewiredRawRows
      (.seq emitAllFanoutPurifyRows
        (.seq emitAllSinkNorRows emitClosingRows)))

def descriptorCost (n gates t : ℕ) : ℕ :=
  ((50 * gates + 8) + 34 + ((11 * n + 6) + (28 * t + 6))) +
    (72 * gates + 6) + (51 * t + 6) + (47 * n + 6) + 68

/-- The full physical expanded table is obtained without any missing
table constructor or semantic adapter as a premise. -/
theorem produceClosedDescriptors_spec
    {n gates B : ℕ} (C : PureCircuit n gates) (hC : C.ProducerWellFormed)
    (hB : 3 < B) (hWire : C.fanoutClosedWireCount < B)
    (hGate : C.fanoutClosedGateCount < B) :
    Spec B
      (fun σ => GateDescriptorArrays C σ ∧
        σ.vars "fanout.raw.wires" = n ∧
        σ.vars "fanout.raw.gates" = gates ∧
        (σ.arrs "fanout.slotWire").length = C.fanoutSlotCount ∧
        (σ.arrs "fanout.firstSlot").length = gates ∧
        (σ.arrs "fanout.secondSlot").length = gates ∧
        (σ.arrs "fanout.current").length = n ∧
        (σ.arrs "fanout.predecessor").length = C.fanoutSlotCount ∧
        ClosedDescriptorPrefixes C.closedCircuit 0 σ)
      produceClosedDescriptors
      (fun σ τ => ClosedDescriptorArrays C.closedCircuit τ ∧
        τ.vars "source.wires" = C.fanoutClosedWireCount ∧
        τ.vars "source.gates" = C.fanoutClosedGateCount ∧
        τ.vars "source.gate.count" = C.fanoutClosedGateCount ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (descriptorCost n gates C.fanoutSlotCount) := by
  intro σ ⟨hRawσ, hnσ, hgσ, hSlotLength, hFirstLength, hSecondLength,
    hCurrentLength, hPredLength, hEmptyσ⟩
  obtain ⟨υ, rMaps, hRawυ, hnυ, hgυ, htυ, hFirstυ, hSecondυ, hPredυ, hSinksυ,
    hSinkWireυ, hSinkGateυ, hCycleWireυ, hCycleGateυ, hAccυ,
    hWiresυ, hGatesυ, hCountυ, _, _⟩ :=
    (produceFanoutMapsAndRoutes_spec C hB hWire hGate)
      σ ⟨hRawσ, hnσ, hgσ, hSlotLength, hFirstLength,
        hSecondLength, hCurrentLength, hPredLength⟩
  have hEmptyυ : ClosedDescriptorPrefixes C.closedCircuit 0 υ := by
    intro f
    rw [rMaps.frame_arr f.closedArrayName (by cases f <;> decide)]
    exact hEmptyσ f
  obtain ⟨θ, rRaw, _, hRawPrefixθ, hgθ, hnθ, _, _, _, _⟩ :=
    (emitAllRewiredRawRows_spec C hC hB hWire hGate)
      υ ⟨hRawυ, hgυ, hnυ, hFirstυ, hSecondυ, hEmptyυ⟩
  have htθ : θ.vars "fanout.slot.count" = C.fanoutSlotCount := by
    rw [rRaw.frame_var "fanout.slot.count" (by decide)]; exact htυ
  have hPredθ : θ.arrs "fanout.predecessor" = predecessorTagWords C := by
    rw [rRaw.frame_arr "fanout.predecessor" (by decide)]; exact hPredυ
  obtain ⟨κ, rPurify, hPurifyPrefixκ, _, hnκ, _, _, _, _, _⟩ :=
    (emitAllFanoutPurifyRows_spec C hB hWire hGate)
      θ ⟨hnθ, hgθ, htθ, hPredθ, hRawPrefixθ⟩
  have rBeforeSink := rRaw.seq rPurify
  have hSinkWireκ : κ.vars "fanout.sink.wireBase" = n + 2 * C.fanoutSlotCount := by
    rw [rBeforeSink.frame_var "fanout.sink.wireBase" (by decide)]; exact hSinkWireυ
  have hSinkGateκ : κ.vars "fanout.sink.gateBase" = gates + C.fanoutSlotCount := by
    rw [rBeforeSink.frame_var "fanout.sink.gateBase" (by decide)]; exact hSinkGateυ
  have hAccκ : κ.vars "fanout.sink.accumulator" = 2 * n + 2 * C.fanoutSlotCount + 1 := by
    rw [rBeforeSink.frame_var "fanout.sink.accumulator" (by decide)]; exact hAccυ
  have hSinksκ : κ.arrs "fanout.current" = sinkTagWords C := by
    rw [rBeforeSink.frame_arr "fanout.current" (by decide)]; exact hSinksυ
  obtain ⟨ζ, rSinks, hSinkPrefixζ, hAccumulatorζ, _, _, _⟩ :=
    (emitAllSinkNorRows_spec C hB hWire hGate)
      κ ⟨hnκ, hSinkWireκ, hSinkGateκ, hAccκ, hSinksκ, hPurifyPrefixκ⟩
  have rBeforeClosing := rBeforeSink.seq rSinks
  have hCycleWireζ : ζ.vars "fanout.cycle.wireBase" = 2 * n + 2 * C.fanoutSlotCount := by
    rw [rBeforeClosing.frame_var "fanout.cycle.wireBase" (by decide)]; exact hCycleWireυ
  have hCycleGateζ : ζ.vars "fanout.cycle.gateBase" = gates + C.fanoutSlotCount + n := by
    rw [rBeforeClosing.frame_var "fanout.cycle.gateBase" (by decide)]; exact hCycleGateυ
  obtain ⟨τ, rClosing, hClosedτ, _, _⟩ :=
    (emitClosingRows_spec C hB hWire hGate)
      ζ ⟨hCycleWireζ, hCycleGateζ, hAccumulatorζ, hSinkPrefixζ⟩
  have rAfterMaps := rRaw.seq (rPurify.seq (rSinks.seq rClosing))
  have rAll : Run B produceClosedDescriptors σ τ
      (descriptorCost n gates C.fanoutSlotCount) := by
    simpa [produceClosedDescriptors, descriptorCost, Nat.add_assoc] using
      rMaps.seq rAfterMaps
  refine ⟨τ, rAll, hClosedτ, ?_, ?_, ?_,
    rAll.frame_inp (by decide), rAll.out_eq (by decide)⟩
  · rw [rAfterMaps.frame_var "source.wires" (by decide)]; exact hWiresυ
  · rw [rAfterMaps.frame_var "source.gates" (by decide)]; exact hGatesυ
  · rw [rAfterMaps.frame_var "source.gate.count" (by decide)]; exact hCountυ

/-- Every preparatory pass and descriptor write together cost only
linearly many RAM instructions in the raw gate count. -/
theorem descriptorCost_le_raw_linear
    {n gates : ℕ} (C : PureCircuit n gates) (hC : C.ProducerWellFormed) :
    descriptorCost n gates C.fanoutSlotCount ≤ 1000 * (gates + 1) := by
  have hn := C.raw_wire_count_le_twice_gates hC
  have ht := C.inputSlot_card_le_twice_gates
  dsimp [descriptorCost, PureCircuit.fanoutSlotCount] at *
  omega

end PureCircuitFanoutPhysicalDescriptorsRAM
end FairDivision.FE.Hardness
