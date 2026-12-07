import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitAllocationTags
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Explicit finite encodings of the tagged fanout circuit

Mathlib already has constructive equivalences for `Fin m ⊕ Fin n` and
`Fin m × Fin n`, and for `Bool ≃ Fin 2`. Given one encoding of the dependent
raw input-slot type as `Fin t`, composing these primitives yields explicit
encodings of every wire and gate tag of the closed circuit. The final cast
only reassociates linear arithmetic bounds.

The remaining input-slot encoding must be constructed by a polynomial
finite enumeration; using a noncomputable `Fintype.equivFin` would not be
sufficient for the eventual polynomial word-level reduction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Constructive code for one input-slot tag paired with one Boolean tag. -/
def slotBoolCode
    (slotCode : C.InputSlot ≃ Fin C.fanoutSlotCount) :
    C.InputSlot × Bool ≃ Fin (C.fanoutSlotCount * 2) :=
  (Equiv.prodCongr slotCode finTwoEquiv.symm).trans
    finProdFinEquiv

/-- Constructive code for a NOR-output tag or a closing-cycle tag. -/
def sinkCycleCode (C : PureCircuit n gates) : Fin n ⊕ Bool ≃ Fin (n + 2) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans
    finSumFinEquiv

/-- Explicit wire-tag encoding from an input-slot code. -/
def closedWireCode
    (slotCode : C.InputSlot ≃ Fin C.fanoutSlotCount) :
    C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount :=
  ((Equiv.sumCongr (Equiv.refl (Fin n))
      ((Equiv.sumCongr (C.slotBoolCode slotCode) C.sinkCycleCode).trans
        finSumFinEquiv)).trans
      finSumFinEquiv).trans
    (Equiv.cast (congrArg Fin (by
      dsimp [fanoutClosedWireCount, fanoutSlotCount]
      omega :
      n + (C.fanoutSlotCount * 2 + (n + 2)) =
        C.fanoutClosedWireCount)))

/-- Explicit gate-tag encoding from the same input-slot code. -/
def closedGateCode
    (slotCode : C.InputSlot ≃ Fin C.fanoutSlotCount) :
    C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount :=
  ((Equiv.sumCongr (Equiv.refl (Fin gates))
      ((Equiv.sumCongr slotCode C.sinkCycleCode).trans
        finSumFinEquiv)).trans
      finSumFinEquiv).trans
    (Equiv.cast (congrArg Fin (by
      dsimp [fanoutClosedGateCount, fanoutSlotCount]
      omega :
      gates + (C.fanoutSlotCount + (n + 2)) =
        C.fanoutClosedGateCount)))

end PureCircuit
end FairDivision.FE.Hardness
