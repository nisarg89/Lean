import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutClosedStoreRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutNumericTags
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPathPrefix
import Mathlib.Tactic

/-!
# Physical sink-NOR descriptor preparation

The sink path is written using one accumulator register.  Its current
value is copied to the next NOR's first input, the streamed terminal
sink of this old wire is read as its second input, and the fresh NOR
output has the dense tagged address.  The accumulator is advanced
after that row is stored.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutSinkPrepareRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

def prepareSinkNor : Com :=
  .seq (.assign "gate.u" (.var "fanout.sink.accumulator"))
    (.seq (.assign "gate.v" (.get "fanout.current" (.var "fanout.wire.i")))
      (.seq (.assign "gate.w" (.add (.var "fanout.sink.wireBase") (.var "fanout.wire.i")))
        (.seq (.assign "source.gate.i"
            (.add (.var "fanout.sink.gateBase") (.var "fanout.wire.i")))
          (.seq (.assign "gate.bit0" (.lit 0))
            (.seq (.assign "gate.bit1" (.lit 1))
              (.assign "gate.arity" (.lit 3)))))))

/-- Exact scalar arithmetic and physical terminal-sink read for one
old wire's sink-NOR row. -/
theorem prepareSinkNor_spec
    (B u acc sink wireBase gateBase : ℕ)
    (hB : 3 < B) (hAcc : acc < B) (hSink : sink < B)
    (hWire : wireBase + u < B) (hGate : gateBase + u < B) :
    Spec B
      (fun σ => σ.vars "fanout.wire.i" = u ∧
        σ.vars "fanout.sink.accumulator" = acc ∧
        σ.vars "fanout.sink.wireBase" = wireBase ∧
        σ.vars "fanout.sink.gateBase" = gateBase ∧
        ∃ hLength : u < (σ.arrs "fanout.current").length,
          (σ.arrs "fanout.current")[u]'hLength = sink)
      prepareSinkNor
      (fun σ τ =>
        τ.vars "source.gate.i" = gateBase + u ∧
        τ.vars "gate.bit0" = 0 ∧ τ.vars "gate.bit1" = 1 ∧
        τ.vars "gate.arity" = 3 ∧
        τ.vars "gate.u" = acc ∧ τ.vars "gate.v" = sink ∧
        τ.vars "gate.w" = wireBase + u ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      19 := by
  intro σ ⟨hu, hacc, hwire, hgate, hLength, hCell⟩
  have hRead : (σ.arrs "fanout.current")[u]? = some sink := by
    rw [List.getElem?_eq_getElem hLength, hCell]
  dsimp [prepareSinkNor]
  run_vcg
  all_goals simp_all <;> omega

/-- The sink path's physical accumulator is the semantic input before
this old-wire index. This includes its first row's closing-cycle input. -/
theorem sinkNorInputTag_prefix {n gates : ℕ}
    (C : PureCircuit n gates) (u : Fin n) :
    C.sinkNorInputTag u =
      FanoutPath.terminal (C.cycleTag true) C.sinkNorTag
        (C.sinkOrder.take u.val) := by
  simpa [PureCircuit.sinkNorInputTag, PureCircuit.sinkOrder] using
    FanoutPath.inputWire_at_eq_terminal_take
      (C.cycleTag true) C.sinkNorTag (List.finRange n)
      (List.nodup_finRange n) u.val (by simp)

/-- Advancing the physical accumulator to the emitted NOR output is
exactly the next semantic path-prefix accumulator. -/
theorem sinkNorAccumulator_succ {n gates : ℕ}
    (C : PureCircuit n gates) (u : Fin n) :
    FanoutPath.terminal (C.cycleTag true) C.sinkNorTag
        (C.sinkOrder.take (u.val + 1)) = C.sinkNorTag u := by
  simpa [PureCircuit.sinkOrder] using
    FanoutPath.terminal_take_succ
      (C.cycleTag true) C.sinkNorTag (List.finRange n)
      u.val (by simp)

/-- Prepared scalar fields coincide with the exact sink-NOR gate in
the already defined constructive closed circuit. -/
theorem prepareSinkNor_registers
    {n gates : ℕ} (C : PureCircuit n gates) (u : Fin n)
    (σ : Env)
    (h0 : σ.vars "gate.bit0" = 0)
    (h1 : σ.vars "gate.bit1" = 1)
    (ha : σ.vars "gate.arity" = 3)
    (hu : σ.vars "gate.u" =
      (C.closedWireCode C.slotCode (C.sinkNorInputTag u)).val)
    (hv : σ.vars "gate.v" =
      (C.closedWireCode C.slotCode (C.fanoutSinkTag u)).val)
    (hw : σ.vars "gate.w" = n + 2 * C.fanoutSlotCount + u.val) :
    DescriptorRegisters
      (C.closedCircuit.gate
        (C.closedGateCode C.slotCode (.inr (.inr (.inl u))))) σ := by
  rw [PureCircuit.closedCircuit, C.taggedCircuit_sink_gate]
  intro f
  cases f <;>
    simp_all [DescriptorField.registerName, DescriptorField.value,
      tag0, tag1, arity, firstAddress, secondAddress, thirdAddress,
      C.closedWireCode_sinkNor_numeric]

end PureCircuitFanoutSinkPrepareRAM
end FairDivision.FE.Hardness
