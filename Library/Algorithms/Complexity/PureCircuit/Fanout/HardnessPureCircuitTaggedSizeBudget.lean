import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitGlobalProducerPorts
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedTrees
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedSink

/-!
# Exact finite size of the tagged Pure-Circuit compiler

There are `gates` rewritten raw gates, one PURIFY gate per raw input
occurrence, one sink NOR per old wire, and two closing NOT gates. The
concrete PURIFY and NOR branch counts identify those two added gate
families. One-producer/one-consumer port bijections then count both
ordered port types as exactly the number of tagged wires.

These are finite cardinality statements. They do not assert a bit-level
runtime for constructing, serializing, or decoding the circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace PureGate

/-- Each raw gate has at most two ordered output ports. -/
theorem outputArity_le_two {n : ℕ} (g : PureGate n) :
    g.outputArity ≤ 2 := by
  cases g <;> simp [outputArity]

end PureGate

/-- A unique preimage for every point makes a function bijective. -/
private theorem bijective_of_unique_preimages
    {α β : Type*} (f : α → β)
    (h : ∀ b : β, ∃! a : α, f a = b) :
    Function.Bijective f := by
  constructor
  · intro a a' heq
    obtain ⟨x, _, huniq⟩ := h (f a)
    exact (huniq a rfl).trans (huniq a' heq.symm).symm
  · intro b
    obtain ⟨a, ha, _⟩ := h b
    exact ⟨a, ha⟩

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The raw producer promise makes the ordered raw output-port count
exactly the raw wire count. -/
theorem raw_outputSlot_card_eq_wire_count
    (hC : C.ProducerWellFormed) :
    Fintype.card C.OutputSlot = n := by
  have hbij : Function.Bijective C.outputSlotWire :=
    bijective_of_unique_preimages C.outputSlotWire
      (C.unique_output_port_of_producerWellFormed hC)
  simpa using
    (Fintype.card_congr (Equiv.ofBijective C.outputSlotWire hbij))

/-- The raw wire count is at most twice its gate count. This also rules
out a huge binary-encoded `n` in a valid one-producer source instance
unless the input table already has comparably many gates. -/
theorem raw_wire_count_le_twice_gates
    (hC : C.ProducerWellFormed) : n ≤ 2 * gates := by
  have hports : Fintype.card C.OutputSlot ≤ 2 * gates := by
    classical
    rw [Fintype.card_sigma]
    calc
      (∑ g : Fin gates,
          Fintype.card (Fin (C.gate g).outputArity)) =
          ∑ g : Fin gates, (C.gate g).outputArity := by simp
      _ ≤ ∑ _g : Fin gates, 2 :=
        Finset.sum_le_sum (fun g _ => (C.gate g).outputArity_le_two)
      _ = 2 * gates := by simp [mul_comm]
  simpa [C.raw_outputSlot_card_eq_wire_count hC] using hports

/-- The concrete PURIFY/NOR branch counts give the exact gate and wire
allocation, before any cost-model claim. -/
theorem taggedCircuit_gate_wire_counts_of_branches
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount) :
    C.fanoutClosedGateCount =
        gates +
          (∑ u : Fin n,
            (C.taggedFanoutTree wireCode u).branchCount) +
          (C.taggedSinkTree wireCode).branchCount + 2 ∧
      C.fanoutClosedWireCount =
        2 * n +
          2 * (∑ u : Fin n,
            (C.taggedFanoutTree wireCode u).branchCount) + 2 := by
  constructor
  · rw [C.taggedFanoutTree_total_branchCount wireCode,
      C.taggedSinkTree_branchCount wireCode]
    rfl
  · rw [C.taggedFanoutTree_total_branchCount wireCode]
    rfl

/-- Both ordered port types of the expanded circuit have cardinality
exactly equal to its wire count, using the two incidence bijections. -/
theorem taggedCircuit_input_output_port_card
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    Fintype.card (C.taggedCircuit wireCode gateCode).InputSlot =
        C.fanoutClosedWireCount ∧
      Fintype.card (C.taggedCircuit wireCode gateCode).OutputSlot =
        C.fanoutClosedWireCount := by
  let E := C.taggedCircuit wireCode gateCode
  have hin : Function.Bijective E.slotWire :=
    bijective_of_unique_preimages E.slotWire
      (C.taggedCircuit_unique_input_ports hC wireCode gateCode)
  have hout : Function.Bijective E.outputSlotWire :=
    bijective_of_unique_preimages E.outputSlotWire
      (C.taggedCircuit_unique_output_ports hC wireCode gateCode)
  constructor
  · simpa [E] using
      (Fintype.card_congr (Equiv.ofBijective E.slotWire hin))
  · simpa [E] using
      (Fintype.card_congr (Equiv.ofBijective E.outputSlotWire hout))

/-- Exact count of gates and both ordered port types in terms of the
actual PURIFY and NOR branches in the concrete expanded circuit. -/
theorem taggedCircuit_total_gate_port_counts
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    Fintype.card (Fin C.fanoutClosedGateCount) =
        gates +
          (∑ u : Fin n,
            (C.taggedFanoutTree wireCode u).branchCount) +
          (C.taggedSinkTree wireCode).branchCount + 2 ∧
      Fintype.card (C.taggedCircuit wireCode gateCode).InputSlot =
        2 * n +
          2 * (∑ u : Fin n,
            (C.taggedFanoutTree wireCode u).branchCount) + 2 ∧
      Fintype.card (C.taggedCircuit wireCode gateCode).OutputSlot =
        2 * n +
          2 * (∑ u : Fin n,
            (C.taggedFanoutTree wireCode u).branchCount) + 2 := by
  have hsize := C.taggedCircuit_gate_wire_counts_of_branches wireCode
  have hports := C.taggedCircuit_input_output_port_card
    hC wireCode gateCode
  constructor
  · simpa using hsize.1
  constructor
  · exact hports.1.trans hsize.2
  · exact hports.2.trans hsize.2

/-- Under the raw one-producer promise, even the wire and gate budgets
are bounded linearly by the raw gate-table length alone. -/
theorem taggedCircuit_size_le_raw_gates
    (hC : C.ProducerWellFormed) :
    C.fanoutClosedWireCount ≤ 8 * gates + 2 ∧
      C.fanoutClosedGateCount ≤ 5 * gates + 2 := by
  have hn := C.raw_wire_count_le_twice_gates hC
  have hw := C.fanoutClosedWireCount_le
  have hg := C.fanoutClosedGateCount_le
  constructor <;> omega

end PureCircuit
end FairDivision.FE.Hardness
