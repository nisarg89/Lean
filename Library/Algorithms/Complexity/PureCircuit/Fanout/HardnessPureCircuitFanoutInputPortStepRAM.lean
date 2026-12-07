import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutInputWireRecords
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Mathlib.Tactic

/-!
# Physical one/two-port occurrence append for one loaded raw gate

The first physical slot address is stored for every gate. NOR stores
one further second-slot address and old-wire word; other gates store
a canonical zero in their unused second-slot cell. These are the
actual tables used to rewire raw gate inputs to dedicated leaves.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutInputPortStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM
open StrongSpernerGateWordWriterRAM
open PureCircuitFanoutInputWireRecords

def appendLoadedInputPorts : Com :=
  .seq (.store "fanout.firstSlot" (.var "source.gate.i")
      (.var "fanout.slot.count"))
    (.seq (.store "fanout.slotWire" (.var "fanout.slot.count") (.var "gate.u"))
      (.seq (.assign "fanout.slot.count"
          (.add (.var "fanout.slot.count") (.lit 1)))
        (.ite (.eq (.var "gate.bit1") (.lit 1))
          (.seq (.store "fanout.secondSlot" (.var "source.gate.i")
              (.var "fanout.slot.count"))
            (.seq (.store "fanout.slotWire" (.var "fanout.slot.count") (.var "gate.v"))
              (.assign "fanout.slot.count"
                (.add (.var "fanout.slot.count") (.lit 1)))))
          (.store "fanout.secondSlot" (.var "source.gate.i") (.lit 0)))))

/-- Exact list update performed by the physical one/two-port append. -/
def appendPortCells {n : ℕ}
    (before : List ℕ) (gate : PureGate n) (k : ℕ) : List ℕ :=
  match gate with
  | .neg u _ => before.set k u.val
  | .nor u v _ => (before.set k u.val).set (k + 1) v.val
  | .purify u _ _ => before.set k u.val

def secondSlotValue {n : ℕ} (gate : PureGate n) (k : ℕ) : ℕ :=
  match gate with
  | .nor _ _ _ => k + 1
  | _ => 0

/-- A fixed finite dispatch writes all source-wire and per-gate slot
cells for the actual gate currently in the descriptor registers. -/
theorem appendLoadedInputPorts_spec
    {n gates B : ℕ} (gate : PureGate n) (g : Fin gates) (k t : ℕ)
    (hB : 3 < B) (hn : n < B) (hG : gates < B) (ht : t < B)
    (hroom : k + gate.inputArity ≤ t) :
    Spec B
      (fun σ => PreparedGate gate σ ∧
        σ.vars "source.gate.i" = g.val ∧
        σ.vars "fanout.slot.count" = k ∧
        (σ.arrs "fanout.slotWire").length = t ∧
        (σ.arrs "fanout.firstSlot").length = gates ∧
        (σ.arrs "fanout.secondSlot").length = gates)
      appendLoadedInputPorts
      (fun σ τ =>
        τ.arrs "fanout.slotWire" = appendPortCells (σ.arrs "fanout.slotWire") gate k ∧
        τ.arrs "fanout.firstSlot" = (σ.arrs "fanout.firstSlot").set g.val k ∧
        τ.arrs "fanout.secondSlot" =
          (σ.arrs "fanout.secondSlot").set g.val (secondSlotValue gate k) ∧
        τ.vars "fanout.slot.count" = k + gate.inputArity ∧
        τ.vars "source.gate.i" = g.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      24 := by
  intro σ ⟨hGate, hIndex, hCount, hWireLength, hFirstLength, hSecondLength⟩
  have hg : g.val < gates := g.isLt
  cases gate with
  | neg u v =>
      rcases hGate with ⟨hTag0, hTag, hArity, hFirst, hSecond⟩
      have hu := u.isLt
      have hv := v.isLt
      dsimp [appendLoadedInputPorts]
      run_vcg
      all_goals
        simp_all [DescriptorField.registerName, DescriptorField.value,
          tag1, firstAddress, secondAddress, PureGate.inputArity,
          appendPortCells, secondSlotValue] <;> omega
  | nor u v w =>
      rcases hGate with ⟨hTag0, hTag, hArity, hFirst, hSecond, hThird⟩
      have hu := u.isLt
      have hv := v.isLt
      have hw := w.isLt
      dsimp [appendLoadedInputPorts]
      run_vcg
      all_goals
        simp_all [DescriptorField.registerName, DescriptorField.value,
          tag1, firstAddress, secondAddress, PureGate.inputArity,
          appendPortCells, secondSlotValue] <;> omega
  | purify u v w =>
      rcases hGate with ⟨hTag0, hTag, hArity, hFirst, hSecond, hThird⟩
      have hu := u.isLt
      have hv := v.isLt
      have hw := w.isLt
      dsimp [appendLoadedInputPorts]
      run_vcg
      all_goals
        simp_all [DescriptorField.registerName, DescriptorField.value,
          tag1, firstAddress, secondAddress, PureGate.inputArity,
          appendPortCells, secondSlotValue] <;> omega

end PureCircuitFanoutInputPortStepRAM
end FairDivision.FE.Hardness
