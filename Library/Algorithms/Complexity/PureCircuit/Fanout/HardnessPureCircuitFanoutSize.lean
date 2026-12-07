import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPorts

/-!
# Size budget for the Pure-Circuit fanout and sink compiler

Let `t` be the number of ordered raw input occurrences. Each wire with `k`
occurrences gets `k` PURIFY gates and `2k` fresh wires: its original wire
is the root, each PURIFY gate adds its named occurrence leaf and one new
continuation wire, including the final sink. Then `n` NOR gates consume the
`n` sink leaves, and two NOT gates close a cycle through fresh wires.

The formulas are exact for the planned finite allocation. These numerical
lemmas are not a substitute for constructing the indexed gate array.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Total ordered input occurrences of the raw circuit. -/
def fanoutSlotCount : ℕ := Fintype.card C.InputSlot

/-- Number of wires after fanout expansion and sink closure. -/
def fanoutClosedWireCount : ℕ :=
  2 * n + 2 * C.fanoutSlotCount + 2

/-- Number of gates after fanout expansion and sink closure. -/
def fanoutClosedGateCount : ℕ :=
  gates + C.fanoutSlotCount + n + 2

/-- The fanout compiler grows only linearly in raw circuit size. -/
theorem fanoutClosedWireCount_le :
    C.fanoutClosedWireCount ≤ 2 * n + 4 * gates + 2 := by
  have ht := C.inputSlot_card_le_twice_gates
  dsimp [fanoutClosedWireCount, fanoutSlotCount]
  omega

/-- Exact gate count is bounded by three raw gates plus the raw wire count. -/
theorem fanoutClosedGateCount_le :
    C.fanoutClosedGateCount ≤ n + 3 * gates + 2 := by
  have ht := C.inputSlot_card_le_twice_gates
  dsimp [fanoutClosedGateCount, fanoutSlotCount]
  omega

end PureCircuit
end FairDivision.FE.Hardness
