import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedArray
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitTagEncoding
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitInputSlotEnumeration
import Mathlib.Data.List.NodupEquivFin

/-!
# Constructive finite codes for the expanded Pure-Circuit

`List.Nodup.getEquivOfForallMemList` is Mathlib's executable equivalence from
an exhaustive duplicate-free list to `Fin`. The raw input slots have one
explicit gate-major enumeration built from `List.finRange`; its index is
the single ingredient needed by the nested Sum/Product tag encodings.
This gives an actual finite expanded circuit, not merely a choice of a
cardinality equivalence. Certifying its polynomial machine cost still needs
an explicit complexity argument, as do its local gate and port incidences.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Executable bijection from raw ordered input ports to their dense finite
indices. Mathlib implements the inverse using the list index. -/
def slotCode : C.InputSlot ≃ Fin C.fanoutSlotCount :=
  (List.Nodup.getEquivOfForallMemList
    C.allInputSlots C.allInputSlots_nodup C.mem_allInputSlots).symm.trans
      (Equiv.cast (congrArg Fin C.allInputSlots_length))

/-- The entire expanded finite circuit with constructive tag names. -/
def closedCircuit :
    PureCircuit C.fanoutClosedWireCount C.fanoutClosedGateCount :=
  C.taggedCircuit (C.closedWireCode C.slotCode)
    (C.closedGateCode C.slotCode)

end PureCircuit
end FairDivision.FE.Hardness
