import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutClosedStoreRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutNumericTags
import Mathlib.Tactic

/-!
# Physical expanded PURIFY gate register preparation

The predecessor table is a physical output of the streaming route
pass.  This fixed command loads its next entry, computes the dense
leaf/continuation and expanded gate addresses, and prepares all six
fields for the shared closed-bank store.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutPurifyPrepareRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

def prepareFanoutPurify : Com :=
  .seq (.assign "gate.u"
      (.get "fanout.predecessor" (.var "fanout.slot.i")))
    (.seq (.assign "fanout.slot.twice" (.mul (.lit 2) (.var "fanout.slot.i")))
      (.seq (.assign "gate.v" (.add (.var "fanout.raw.wires") (.var "fanout.slot.twice")))
        (.seq (.assign "gate.w" (.add (.var "gate.v") (.lit 1)))
          (.seq (.assign "source.gate.i" (.add (.var "fanout.raw.gates") (.var "fanout.slot.i")))
            (.seq (.assign "gate.bit0" (.lit 1))
              (.seq (.assign "gate.bit1" (.lit 0))
                (.assign "gate.arity" (.lit 3))))))))

/-- All semantic hypotheses are numerical addresses of the actual
expanded PURIFY gate; the predecessor is read from its stored bank. -/
theorem prepareFanoutPurify_spec
    (B n g t i previous : ℕ)
    (hB : 3 < B) (hi : i < t)
    (hWire : 2 * n + 2 * t + 2 < B)
    (hGate : g + t + n + 2 < B)
    (hPrevious : previous < B) :
    Spec B
      (fun σ => σ.vars "fanout.raw.wires" = n ∧
        σ.vars "fanout.raw.gates" = g ∧
        σ.vars "fanout.slot.i" = i ∧
        ∃ hLength : i < (σ.arrs "fanout.predecessor").length,
          (σ.arrs "fanout.predecessor")[i]'hLength = previous)
      prepareFanoutPurify
      (fun σ τ =>
        τ.vars "source.gate.i" = g + i ∧
        τ.vars "gate.bit0" = 1 ∧ τ.vars "gate.bit1" = 0 ∧
        τ.vars "gate.arity" = 3 ∧
        τ.vars "gate.u" = previous ∧
        τ.vars "gate.v" = n + 2 * i ∧
        τ.vars "gate.w" = n + 2 * i + 1 ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      25 := by
  intro σ ⟨hn, hg, hiσ, hLength, hCell⟩
  have hRead : (σ.arrs "fanout.predecessor")[i]? = some previous := by
    rw [List.getElem?_eq_getElem hLength, hCell]
  dsimp [prepareFanoutPurify]
  run_vcg
  all_goals simp_all <;> omega

/-- The prepared six fields are precisely the tagged finite PURIFY
row of the constructive closed circuit. -/
theorem prepareFanoutPurify_registers
    {n gates : ℕ} (C : PureCircuit n gates) (slot : C.InputSlot)
    (σ : Env)
    (h0 : σ.vars "gate.bit0" = 1)
    (h1 : σ.vars "gate.bit1" = 0)
    (ha : σ.vars "gate.arity" = 3)
    (hu : σ.vars "gate.u" =
      (C.closedWireCode C.slotCode (C.fanoutInputTag slot)).val)
    (hv : σ.vars "gate.v" = n + 2 * (C.slotCode slot).val)
    (hw : σ.vars "gate.w" = n + 2 * (C.slotCode slot).val + 1) :
    DescriptorRegisters
      (C.closedCircuit.gate
        (C.closedGateCode C.slotCode (.inr (.inl slot)))) σ := by
  rw [PureCircuit.closedCircuit, C.taggedCircuit_fanout_gate]
  intro f
  cases f <;>
    simp_all [DescriptorField.registerName, DescriptorField.value,
      tag0, tag1, arity, firstAddress, secondAddress, thirdAddress,
      C.closedWireCode_leaf_numeric, C.closedWireCode_continuation_numeric]

end PureCircuitFanoutPurifyPrepareRAM
end FairDivision.FE.Hardness
