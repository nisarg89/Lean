import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutInputPortLoopRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutNumericRouteMeaning
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutCountsRAM
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Physical raw descriptors to every fanout map, route, and scalar base

This is the complete preparatory fanout command. It enumerates all
actual input occurrences and per-gate leaf slots, computes final
counts and bases, initializes old-wire current addresses, and streams
all predecessor and terminal-sink tables. Every semantic route bank
is a physical output of these commands.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutMapsAndRoutesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerGateDescriptorRAM
open PureCircuitFanoutInputPortLoopRAM
open PureCircuitFanoutInputPortPrefix
open PureCircuitFanoutInputWireRecords
open PureCircuitFanoutNumericRouteMeaning
open PureCircuitFanoutCountsRAM
open PureCircuitFanoutCurrentInitRAM
open PureCircuitFanoutPurifyRowsRAM
open PureCircuitFanoutSinkRowsRAM

def produceFanoutMapsAndRoutes : Com :=
  .seq enumerateInputPorts
    (.seq setupClosedCounts initializeAndRouteAllOccurrences)

/-- All remaining bank hypotheses are capacities, with the original
raw descriptor table as the only initialized nonzero input data. -/
theorem produceFanoutMapsAndRoutes_spec
    {n gates B : ℕ} (C : PureCircuit n gates)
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
        (σ.arrs "fanout.predecessor").length = C.fanoutSlotCount)
      produceFanoutMapsAndRoutes
      (fun σ τ => GateDescriptorArrays C τ ∧
        τ.vars "fanout.raw.wires" = n ∧
        τ.vars "fanout.raw.gates" = gates ∧
        τ.vars "fanout.slot.count" = C.fanoutSlotCount ∧
        τ.arrs "fanout.firstSlot" = firstSlotWords C ∧
        τ.arrs "fanout.secondSlot" = secondSlotWords C ∧
        τ.arrs "fanout.predecessor" = predecessorTagWords C ∧
        τ.arrs "fanout.current" = sinkTagWords C ∧
        τ.vars "fanout.sink.wireBase" = n + 2 * C.fanoutSlotCount ∧
        τ.vars "fanout.sink.gateBase" = gates + C.fanoutSlotCount ∧
        τ.vars "fanout.cycle.wireBase" = 2 * n + 2 * C.fanoutSlotCount ∧
        τ.vars "fanout.cycle.gateBase" = gates + C.fanoutSlotCount + n ∧
        τ.vars "fanout.sink.accumulator" = 2 * n + 2 * C.fanoutSlotCount + 1 ∧
        τ.vars "source.wires" = C.fanoutClosedWireCount ∧
        τ.vars "source.gates" = C.fanoutClosedGateCount ∧
        τ.vars "source.gate.count" = C.fanoutClosedGateCount ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((50 * gates + 8) + 34 +
        ((11 * n + 6) + (28 * C.fanoutSlotCount + 6))) := by
  intro σ ⟨hRawσ, hnσ, hgσ, hSlotsLength, hFirstLength,
    hSecondLength, hCurrentLength, hPredLength⟩
  have hnB : n < B := by dsimp [PureCircuit.fanoutClosedWireCount] at hWire; omega
  have hgB : gates < B := by dsimp [PureCircuit.fanoutClosedGateCount] at hGate; omega
  have htB : C.fanoutSlotCount < B := by
    dsimp [PureCircuit.fanoutClosedWireCount] at hWire
    omega
  obtain ⟨υ, rEnumerate, hRawυ, hSlotsυ, hFirstυ, hSecondυ,
    htυ, hgυ, _, _⟩ :=
    (enumerateInputPorts_spec C hB hnB hgB htB)
      σ ⟨hRawσ, hgσ, hSlotsLength, hFirstLength, hSecondLength⟩
  have hnυ : υ.vars "fanout.raw.wires" = n := by
    rw [rEnumerate.frame_var "fanout.raw.wires" (by decide)]; exact hnσ
  obtain ⟨θ, rCounts, hSinkWireθ, hSinkGateθ, hCycleWireθ, hCycleGateθ,
    hAccθ, hWiresθ, hGatesθ, hCountθ, hnθ, hgθ, htθ,
    hArraysθ, _, _⟩ :=
    (setupClosedCounts_spec B n gates C.fanoutSlotCount hB
      (by simpa [PureCircuit.fanoutClosedWireCount] using hWire)
      (by simpa [PureCircuit.fanoutClosedGateCount] using hGate))
      υ ⟨hnυ, hgυ, htυ⟩
  have hCurrentLengthθ : (θ.arrs "fanout.current").length = n := by
    rw [hArraysθ, rEnumerate.frame_arr "fanout.current" (by decide)]
    exact hCurrentLength
  have hPredLengthθ : (θ.arrs "fanout.predecessor").length = C.fanoutSlotCount := by
    rw [hArraysθ, rEnumerate.frame_arr "fanout.predecessor" (by decide)]
    exact hPredLength
  obtain ⟨τ, rRoute, hPredτ, hCurrentτ, _, _, hnτ, hgSlotsτ, _, _⟩ :=
    (initializeAndRouteAllOccurrences_spec B n C.fanoutSlotCount (oldWireAt C)
      (by simpa [PureCircuit.fanoutClosedWireCount] using hWire)
      (oldWireAt_bound C))
      θ ⟨hnθ, htθ,
        by rw [hArraysθ, hSlotsυ, inputWireWords_eq_arrOf],
        Lax109476Proofs.RamZeroArray.exists_arrOf _ _ hCurrentLengthθ,
        hPredLengthθ⟩
  have rAll : Run B produceFanoutMapsAndRoutes σ τ
      ((50 * gates + 8) + 34 + ((11 * n + 6) + (28 * C.fanoutSlotCount + 6))) := by
    exact (rEnumerate.seq (rCounts.seq rRoute)).mono (by omega)
  have hRawτ : GateDescriptorArrays C τ := by
    rcases hRawσ with ⟨h0, h1, ha, hu, hv, hw⟩
    exact ⟨(rAll.frame_arr _ (by decide)).trans h0,
      (rAll.frame_arr _ (by decide)).trans h1,
      (rAll.frame_arr _ (by decide)).trans ha,
      (rAll.frame_arr _ (by decide)).trans hu,
      (rAll.frame_arr _ (by decide)).trans hv,
      (rAll.frame_arr _ (by decide)).trans hw⟩
  have hgτ : τ.vars "fanout.raw.gates" = gates := by
    rw [rRoute.frame_var "fanout.raw.gates" (by decide)]; exact hgθ
  have hFirstτ : τ.arrs "fanout.firstSlot" = firstSlotWords C := by
    rw [rRoute.frame_arr "fanout.firstSlot" (by decide), hArraysθ]; exact hFirstυ
  have hSecondτ : τ.arrs "fanout.secondSlot" = secondSlotWords C := by
    rw [rRoute.frame_arr "fanout.secondSlot" (by decide), hArraysθ]; exact hSecondυ
  obtain ⟨hPredExact, hSinkExact⟩ := numericRouteArrays_exact C
  refine ⟨τ, rAll, hRawτ, hnτ, hgτ, hgSlotsτ, hFirstτ, hSecondτ,
    hPredτ.trans hPredExact, hCurrentτ.trans hSinkExact,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rAll.frame_inp (by decide), rAll.out_eq (by decide)⟩
  · rw [rRoute.frame_var "fanout.sink.wireBase" (by decide)]; exact hSinkWireθ
  · rw [rRoute.frame_var "fanout.sink.gateBase" (by decide)]; exact hSinkGateθ
  · rw [rRoute.frame_var "fanout.cycle.wireBase" (by decide)]; exact hCycleWireθ
  · rw [rRoute.frame_var "fanout.cycle.gateBase" (by decide)]; exact hCycleGateθ
  · rw [rRoute.frame_var "fanout.sink.accumulator" (by decide)]; exact hAccθ
  · rw [rRoute.frame_var "source.wires" (by decide)]
    simpa [PureCircuit.fanoutClosedWireCount] using hWiresθ
  · rw [rRoute.frame_var "source.gates" (by decide)]
    simpa [PureCircuit.fanoutClosedGateCount] using hGatesθ
  · rw [rRoute.frame_var "source.gate.count" (by decide)]
    simpa [PureCircuit.fanoutClosedGateCount] using hCountθ

end PureCircuitFanoutMapsAndRoutesRAM
end FairDivision.FE.Hardness
