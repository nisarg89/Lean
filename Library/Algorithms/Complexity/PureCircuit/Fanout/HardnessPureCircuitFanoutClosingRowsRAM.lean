import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutCountsRAM
import Mathlib.Tactic

/-!
# Physical final two closing NOT descriptors

The first NOT sends the closing-cycle input to its output.  The
second sends the complete sink-NOR accumulator back to the cycle
input.  The sink accumulator already handles the empty old-wire case.
Both rows are fixed straight-line programs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutClosingRowsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM
open PureCircuitFanoutClosedStoreRAM

def prepareFirstClosingNot : Com :=
  .seq (.assign "source.gate.i" (.var "fanout.cycle.gateBase"))
    (.seq (.assign "gate.bit0" (.lit 0))
      (.seq (.assign "gate.bit1" (.lit 0))
        (.seq (.assign "gate.arity" (.lit 2))
          (.seq (.assign "gate.u" (.var "fanout.cycle.wireBase"))
            (.seq (.assign "gate.v" (.add (.var "fanout.cycle.wireBase") (.lit 1)))
              (.assign "gate.w" (.lit 0)))))))

def prepareSecondClosingNot : Com :=
  .seq (.assign "source.gate.i" (.add (.var "fanout.cycle.gateBase") (.lit 1)))
    (.seq (.assign "gate.bit0" (.lit 0))
      (.seq (.assign "gate.bit1" (.lit 0))
        (.seq (.assign "gate.arity" (.lit 2))
          (.seq (.assign "gate.u" (.var "fanout.sink.accumulator"))
            (.seq (.assign "gate.v" (.var "fanout.cycle.wireBase"))
              (.assign "gate.w" (.lit 0)))))))

def emitClosingRows : Com :=
  .seq prepareFirstClosingNot
    (.seq storeClosedPreparedDescriptor
      (.seq prepareSecondClosingNot storeClosedPreparedDescriptor))

/-- The two physical closing rows finish the entire closed-circuit
bank, without assumptions about Boolean values on the closing cycle. -/
theorem emitClosingRows_spec
    {n gates B : ℕ} (C : PureCircuit n gates)
    (hB : 3 < B) (hWire : C.fanoutClosedWireCount < B)
    (hGate : C.fanoutClosedGateCount < B) :
    Spec B
      (fun σ =>
        σ.vars "fanout.cycle.wireBase" = 2 * n + 2 * C.fanoutSlotCount ∧
        σ.vars "fanout.cycle.gateBase" = gates + C.fanoutSlotCount + n ∧
        σ.vars "fanout.sink.accumulator" =
          (C.closedWireCode C.slotCode C.closureRootTag).val ∧
        ClosedDescriptorPrefixes C.closedCircuit
          (gates + C.fanoutSlotCount + n) σ)
      emitClosingRows
      (fun σ τ => ClosedDescriptorArrays C.closedCircuit τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      68 := by
  intro σ ⟨hWireBase, hGateBase, hAccumulator, hPrefix⟩
  let first := C.closedGateCode C.slotCode (.inr (.inr (.inr false)))
  let second := C.closedGateCode C.slotCode (.inr (.inr (.inr true)))
  have hFirst : first.val = gates + C.fanoutSlotCount + n := by
    simpa [first] using C.closedGateCode_cycle_numeric false
  have hSecond : second.val = gates + C.fanoutSlotCount + n + 1 := by
    simpa [second] using C.closedGateCode_cycle_numeric true
  have firstGate : C.closedCircuit.gate first =
      .neg (C.closedWireCode C.slotCode (C.cycleTag false))
        (C.closedWireCode C.slotCode (C.cycleTag true)) :=
    C.taggedCircuit_first_not _ _
  have secondGate : C.closedCircuit.gate second =
      .neg (C.closedWireCode C.slotCode C.closureRootTag)
        (C.closedWireCode C.slotCode (C.cycleTag false)) :=
    C.taggedCircuit_last_not _ _
  have cycleInput : (C.closedWireCode C.slotCode (C.cycleTag false)).val =
      2 * n + 2 * C.fanoutSlotCount := by
    simpa using C.closedWireCode_cycle_numeric false
  have cycleOutput : (C.closedWireCode C.slotCode (C.cycleTag true)).val =
      2 * n + 2 * C.fanoutSlotCount + 1 := by
    simpa using C.closedWireCode_cycle_numeric true
  have hFirstRun : Spec B
      (fun ρ => ρ.vars "fanout.cycle.wireBase" = 2 * n + 2 * C.fanoutSlotCount ∧
        ρ.vars "fanout.cycle.gateBase" = gates + C.fanoutSlotCount + n)
      prepareFirstClosingNot
      (fun ρ υ => υ.vars "source.gate.i" = first.val ∧
        DescriptorRegisters (C.closedCircuit.gate first) υ ∧
        υ.arrs = ρ.arrs)
      16 := by
    intro ρ ⟨hw, hg⟩
    dsimp [prepareFirstClosingNot]
    run_vcg
    all_goals simp_all [DescriptorRegisters, firstGate,
      PureCircuit.fanoutClosedWireCount, PureCircuit.fanoutClosedGateCount]
    all_goals first
      | omega
      | intro f
        cases f <;>
          simp_all [DescriptorField.registerName, DescriptorField.value,
            tag0, tag1, arity, firstAddress, secondAddress, thirdAddress,
            cycleInput, cycleOutput]
  obtain ⟨υ, rFirstPrepare, hFirstCursor, hFirstRegisters, hArraysυ⟩ :=
    hFirstRun σ ⟨hWireBase, hGateBase⟩
  have hPrefixυ : ClosedDescriptorPrefixes C.closedCircuit first.val υ := by
    simpa [ClosedDescriptorPrefixes, hArraysυ, hFirst] using hPrefix
  obtain ⟨θ, rFirstStore, hPrefixθ, _, _, _⟩ :=
    (storeClosedPreparedDescriptor_spec C.closedCircuit first hB hWire hGate)
      υ ⟨hFirstCursor, hFirstRegisters, hPrefixυ⟩
  have rFirst := rFirstPrepare.seq rFirstStore
  have hWireBaseθ : θ.vars "fanout.cycle.wireBase" =
      2 * n + 2 * C.fanoutSlotCount := by
    rw [rFirst.frame_var "fanout.cycle.wireBase" (by decide)]; exact hWireBase
  have hGateBaseθ : θ.vars "fanout.cycle.gateBase" =
      gates + C.fanoutSlotCount + n := by
    rw [rFirst.frame_var "fanout.cycle.gateBase" (by decide)]; exact hGateBase
  have hAccumulatorθ : θ.vars "fanout.sink.accumulator" =
      (C.closedWireCode C.slotCode C.closureRootTag).val := by
    rw [rFirst.frame_var "fanout.sink.accumulator" (by decide)]; exact hAccumulator
  have hSecondRun : Spec B
      (fun ρ => ρ.vars "fanout.cycle.wireBase" = 2 * n + 2 * C.fanoutSlotCount ∧
        ρ.vars "fanout.cycle.gateBase" = gates + C.fanoutSlotCount + n ∧
        ρ.vars "fanout.sink.accumulator" =
          (C.closedWireCode C.slotCode C.closureRootTag).val)
      prepareSecondClosingNot
      (fun ρ κ => κ.vars "source.gate.i" = second.val ∧
        DescriptorRegisters (C.closedCircuit.gate second) κ ∧
        κ.arrs = ρ.arrs)
      16 := by
    intro ρ ⟨hw, hg, hacc⟩
    have hRoot := (C.closedWireCode C.slotCode C.closureRootTag).isLt
    dsimp [prepareSecondClosingNot]
    run_vcg
    all_goals simp_all [DescriptorRegisters, secondGate,
      PureCircuit.fanoutClosedWireCount, PureCircuit.fanoutClosedGateCount]
    all_goals first
      | omega
      | intro f
        cases f <;>
          simp_all [DescriptorField.registerName, DescriptorField.value,
            tag0, tag1, arity, firstAddress, secondAddress, thirdAddress,
            cycleInput]
  obtain ⟨κ, rSecondPrepare, hSecondCursor, hSecondRegisters, hArraysκ⟩ :=
    hSecondRun θ ⟨hWireBaseθ, hGateBaseθ, hAccumulatorθ⟩
  have hPrefixκ : ClosedDescriptorPrefixes C.closedCircuit second.val κ := by
    simpa [ClosedDescriptorPrefixes, hArraysκ, hFirst, hSecond] using hPrefixθ
  obtain ⟨τ, rSecondStore, hPrefixτ, _, _, _⟩ :=
    (storeClosedPreparedDescriptor_spec C.closedCircuit second hB hWire hGate)
      κ ⟨hSecondCursor, hSecondRegisters, hPrefixκ⟩
  have rAll : Run B emitClosingRows σ τ 68 := by
    simpa [emitClosingRows] using
      rFirstPrepare.seq (rFirstStore.seq (rSecondPrepare.seq rSecondStore))
  refine ⟨τ, rAll, ?_, rAll.frame_inp (by decide), rAll.out_eq (by decide)⟩
  apply closedDescriptorPrefixes_finish
  simpa [hSecond, PureCircuit.fanoutClosedGateCount] using hPrefixτ

end PureCircuitFanoutClosingRowsRAM
end FairDivision.FE.Hardness
