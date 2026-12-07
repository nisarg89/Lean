import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitProducerWellFormed
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Sum

/-!
# Input occurrences for the Pure-Circuit fanout compiler

A gate input is a *slot*, not merely a wire in a set: the NOR gate has two
ordered input slots. Mathlib's `Equiv.sigmaFiberEquiv` partitions all slots
by their source wire. This is the finite indexing used in DFHM Appendix
A.2 Step 1 to assign one distinct PURIFY leaf to each occurrence of a wire.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace PureGate

/-- Number of ordered input ports of one source gate. -/
def inputArity {n : ℕ} : PureGate n → ℕ
  | .neg _ _ => 1
  | .nor _ _ _ => 2
  | .purify _ _ _ => 1

/-- The wire read at an ordered input port. -/
def inputAt {n : ℕ} (g : PureGate n) : Fin g.inputArity → Fin n :=
  match g with
  | .neg u _ => fun _ => u
  | .nor u v _ => fun j => if j.val = 0 then u else v
  | .purify u _ _ => fun _ => u

/-- Every gate has one or two input occurrences. -/
theorem inputArity_le_two {n : ℕ} (g : PureGate n) :
    g.inputArity ≤ 2 := by
  cases g <;> simp [inputArity]

end PureGate

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- A gate index together with one of that gate's ordered input ports. -/
abbrev InputSlot : Type :=
  Σ g : Fin gates, Fin (C.gate g).inputArity

/-- The old wire read by a gate-input occurrence. -/
def slotWire (slot : C.InputSlot) : Fin n :=
  (C.gate slot.1).inputAt slot.2

/-- The occurrences of one wire, including their gate and port indices. -/
abbrev Occurrence (u : Fin n) : Type :=
  {slot : C.InputSlot // C.slotWire slot = u}

/-- Mathlib's canonical partition of input slots by their wire. Its inverse
is the source-level assignment of one leaf to each gate-input occurrence. -/
def occurrenceEquiv :
    (Σ u : Fin n, C.Occurrence u) ≃ C.InputSlot :=
  Equiv.sigmaFiberEquiv C.slotWire

/-- The total number of per-wire fanout leaves equals the number of gate
input slots. This is the count behind the linear-size PURIFY expansion. -/
theorem occurrence_card_sum :
    (∑ u : Fin n, Fintype.card (C.Occurrence u)) =
      Fintype.card C.InputSlot := by
  classical
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr C.occurrenceEquiv

/-- Since every source gate reads at most two wires, the number of input
occurrences is at most twice the gate count. -/
theorem inputSlot_card_le_twice_gates :
    Fintype.card C.InputSlot ≤ 2 * gates := by
  classical
  rw [Fintype.card_sigma]
  calc
    (∑ g : Fin gates, Fintype.card (Fin (C.gate g).inputArity)) =
        ∑ g : Fin gates, (C.gate g).inputArity := by simp
    _ ≤ ∑ _g : Fin gates, 2 :=
      Finset.sum_le_sum (fun g _ => (C.gate g).inputArity_le_two)
    _ = 2 * gates := by simp [mul_comm]

end PureCircuit
end FairDivision.FE.Hardness
