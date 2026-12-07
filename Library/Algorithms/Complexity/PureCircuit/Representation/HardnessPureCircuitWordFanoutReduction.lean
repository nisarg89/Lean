import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordCodec
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitGlobalProducerPorts
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSlotCode
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedTrees

/-!
# Concrete fanout certificate and its Boolean word

The staged tagged circuit discharges every field of the earlier
`FanoutCertificate` interface: actual finite tree gates, the raw rewired
gates, local well-formedness, and the two global port bijections. This
makes every satisfying expanded assignment decode to a satisfying raw
assignment. The concrete slot code then gives one finite circuit and a
framed Boolean word for it.

This is  `pureFanoutWord` is a mathematical
function; no polynomial TM2 runtime or answer-word decoder is asserted.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The tagged circuit satisfies the exact finite proof fields required
by the raw-to-restricted Pure-Circuit semantic decoder. -/
def taggedFanoutCertificate
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    FanoutCertificate C (C.taggedCircuit wireCode gateCode) where
  wire_count := rfl
  gate_count := rfl
  old := fun u => wireCode (C.oldTag u)
  copy := fun g u => wireCode (C.copyTag g u)
  tree := C.taggedFanoutTree wireCode
  tree_root := C.taggedFanoutTree_root wireCode
  tree_gated := C.taggedFanoutTree_gated wireCode gateCode
  copy_leaf := C.taggedFanoutTree_copy_leaf wireCode
  raw_gate := fun g =>
    ⟨gateCode (.inl g), C.taggedCircuit_raw_gate wireCode gateCode g⟩
  local_wellFormed := C.taggedCircuit_locally_wellFormed hC wireCode gateCode
  unique_output_port := C.taggedCircuit_unique_output_ports hC wireCode gateCode
  unique_input_port := C.taggedCircuit_unique_input_ports hC wireCode gateCode

/-- The explicitly encoded `Fin` circuit gets the same certificate. -/
def closedFanoutCertificate
    (hC : C.ProducerWellFormed) :
    FanoutCertificate C C.closedCircuit := by
  exact C.taggedFanoutCertificate hC
    (C.closedWireCode C.slotCode) (C.closedGateCode C.slotCode)

/-- The actual closed circuit is restricted one-producer/one-consumer. -/
theorem closedCircuit_wellFormed
    (hC : C.ProducerWellFormed) : C.closedCircuit.WellFormed :=
  (C.closedFanoutCertificate hC).expanded_wellFormed

/-- Every solution of the concrete closed circuit restricts to a raw
solution. The decoder needs only pure-root propagation, and makes no
claim that the fresh closing cycle has a Boolean value. -/
theorem closedCircuit_solution_decodes
    (hC : C.ProducerWellFormed)
    (x : Fin C.fanoutClosedWireCount → PureValue)
    (hx : C.closedCircuit.IsSolution x) :
    C.IsSolution (fun u =>
      x ((C.closedWireCode C.slotCode) (C.oldTag u))) := by
  exact (C.closedFanoutCertificate hC).decode_solution x hx

/-- The finite expanded circuit serialized as a framed Boolean word. -/
def pureFanoutWord : List Bool :=
  pureCircuitBits C.closedCircuit

/-- The word parser recovers precisely the constructed closed circuit. -/
theorem decodePureFanoutWord :
    decodePureCircuitWord C.pureFanoutWord =
      some (⟨C.fanoutClosedWireCount,
        C.fanoutClosedGateCount, C.closedCircuit⟩ : PackedPureCircuit) := by
  exact decodePureCircuitWord_roundtrip C.closedCircuit

/-- The source-level search reduction: the emitted word is a valid
encoding of the closed restricted circuit, and every solution of that
circuit decodes to a raw solution. Polynomial word construction and
answer-word parsing are still separate obligations. -/
theorem pureFanoutWord_reduction_sound
    (hC : C.ProducerWellFormed) :
    decodePureCircuitWord C.pureFanoutWord =
        some (⟨C.fanoutClosedWireCount,
          C.fanoutClosedGateCount, C.closedCircuit⟩ : PackedPureCircuit) ∧
      C.closedCircuit.WellFormed ∧
      ∀ x : Fin C.fanoutClosedWireCount → PureValue,
        C.closedCircuit.IsSolution x →
          C.IsSolution (fun u =>
            x ((C.closedWireCode C.slotCode) (C.oldTag u))) := by
  exact ⟨C.decodePureFanoutWord, C.closedCircuit_wellFormed hC,
    fun x hx => C.closedCircuit_solution_decodes hC x hx⟩

end PureCircuit
end FairDivision.FE.Hardness
