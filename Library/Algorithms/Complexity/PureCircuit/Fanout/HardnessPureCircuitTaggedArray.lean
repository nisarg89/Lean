import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitRawInputRouting
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutCertificate

/-!
# The actual tagged raw-to-restricted gate array

Given explicit finite encodings of the disjoint wire and gate tags, this
module defines every gate of the expanded Pure-Circuit: rewired raw gates,
one PURIFY per input occurrence, one NOR per old sink, and two closing NOT
gates. The tag encodings are parameters so that the eventual word-level PPAD
reduction can supply computable encodings and prove their cost.

The raw gate embeddings are proved below. Proving all local gates well formed
and the full port bijections remains open; those facts will construct the
`FanoutCertificate` from this array. No statement here asserts the missing
source PPAD-hardness theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The explicit gate at each disjoint tagged gate name. -/
def taggedGate
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount) :
    C.ClosedGateTag → PureGate C.fanoutClosedWireCount
  | .inl g =>
      (C.gate g).rewireInputs
        (fun u => wireCode (C.oldTag u))
        (fun u => wireCode (C.copyTag g u))
  | .inr (.inl slot) =>
      .purify (wireCode (C.fanoutInputTag slot))
        (wireCode (C.leafTag slot))
        (wireCode (C.continuationTag slot))
  | .inr (.inr (.inl u)) =>
      .nor (wireCode (C.sinkNorInputTag u))
        (wireCode (C.fanoutSinkTag u))
        (wireCode (C.sinkNorTag u))
  | .inr (.inr (.inr false)) =>
      .neg (wireCode (C.cycleTag false))
        (wireCode (C.cycleTag true))
  | .inr (.inr (.inr true)) =>
      .neg (wireCode C.closureRootTag)
        (wireCode (C.cycleTag false))

/-- Concrete finite Pure-Circuit from a gate-tag-to-`Fin` encoding. -/
def taggedCircuit
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    PureCircuit C.fanoutClosedWireCount C.fanoutClosedGateCount where
  gate h := C.taggedGate wireCode (gateCode.symm h)

/-- Every raw gate occurs in the expanded gate array in precisely the
rewired form needed by the semantic decoder. -/
theorem taggedCircuit_raw_gate
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (g : Fin gates) :
    (C.taggedCircuit wireCode gateCode).gate (gateCode (.inl g)) =
      (C.gate g).rewireInputs
        (fun u => wireCode (C.oldTag u))
        (fun u => wireCode (C.copyTag g u)) := by
  simp [taggedCircuit, taggedGate]

/-- Every input occurrence contributes its one named PURIFY gate. -/
theorem taggedCircuit_fanout_gate
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (slot : C.InputSlot) :
    (C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inl slot))) =
      .purify (wireCode (C.fanoutInputTag slot))
        (wireCode (C.leafTag slot))
        (wireCode (C.continuationTag slot)) := by
  simp [taggedCircuit, taggedGate]

/-- Every old sink contributes its one named NOR gate. -/
theorem taggedCircuit_sink_gate
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (u : Fin n) :
    (C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inl u)))) =
      .nor (wireCode (C.sinkNorInputTag u))
        (wireCode (C.fanoutSinkTag u))
        (wireCode (C.sinkNorTag u)) := by
  simp [taggedCircuit, taggedGate]

/-- The first closing NOT sends its input into the NOR accumulator. -/
theorem taggedCircuit_first_not
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    (C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr false)))) =
      .neg (wireCode (C.cycleTag false))
        (wireCode (C.cycleTag true)) := by
  simp [taggedCircuit, taggedGate]

/-- The second closing NOT returns the NOR root to the first NOT input. -/
theorem taggedCircuit_last_not
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    (C.taggedCircuit wireCode gateCode).gate
        (gateCode (.inr (.inr (.inr true)))) =
      .neg (wireCode C.closureRootTag)
        (wireCode (C.cycleTag false)) := by
  simp [taggedCircuit, taggedGate]

end PureCircuit
end FairDivision.FE.Hardness
