import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutSize
import Mathlib.Data.Fintype.Card

/-!
# Collision-free names for the fanout compiler

The explicit compiler uses disjoint tagged wire and gate names before
reindexing them by `Fin`. The tags distinguish old wires, each occurrence's
PURIFY leaf and continuation wire, each sink-NOR output, and the two closing
NOT wires. This ensures that every required freshness fact follows by
constructor disjointness rather than arithmetic inequalities.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Old wires, two fresh wires per ordered input occurrence, one NOR output
per old wire, and two wires for the closing NOT cycle. -/
abbrev ClosedWireTag : Type :=
  Fin n ⊕ ((C.InputSlot × Bool) ⊕ (Fin n ⊕ Bool))

/-- Old gates, one PURIFY per occurrence, one NOR per old wire, and two
closing NOT gates. -/
abbrev ClosedGateTag : Type :=
  Fin gates ⊕ (C.InputSlot ⊕ (Fin n ⊕ Bool))

/-- The tagged allocation has the exact planned number of wire names. -/
theorem card_closedWireTag :
    Fintype.card C.ClosedWireTag = C.fanoutClosedWireCount := by
  classical
  simp [ClosedWireTag, fanoutClosedWireCount, fanoutSlotCount,
    Fintype.card_sum, Fintype.card_prod] <;> omega

/-- The tagged allocation has the exact planned number of gate names. -/
theorem card_closedGateTag :
    Fintype.card C.ClosedGateTag = C.fanoutClosedGateCount := by
  classical
  simp [ClosedGateTag, fanoutClosedGateCount, fanoutSlotCount,
    Fintype.card_sum] <;> omega

end PureCircuit
end FairDivision.FE.Hardness
