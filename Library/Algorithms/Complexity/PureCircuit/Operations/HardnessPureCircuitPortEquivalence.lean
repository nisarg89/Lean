import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitRawProducerPorts

/-!
# Gate-level and port-level incidence agree for locally well-formed gates

The source `WellFormed` predicate says every wire has one producing and one
consuming gate. Because local gates use distinct input and output positions,
this is equivalent to uniqueness of the corresponding ordered ports. The
forward direction lets the fanout compiler reason at ports without changing
the source promise given to FE's threshold bridge.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace PureGate

/-- Distinct input ports of a locally well-formed gate read distinct wires.
The only nontrivial case is NOR's two input positions. -/
theorem inputAt_injective {n : ℕ} (g : PureGate n)
    (hg : g.WellFormed) : Function.Injective g.inputAt := by
  cases g with
  | neg u v =>
      intro i j _
      change Fin 1 at i j
      exact Fin.ext ((Nat.lt_one_iff.mp i.isLt).trans
        (Nat.lt_one_iff.mp j.isLt).symm)
  | purify u v w =>
      intro i j _
      change Fin 1 at i j
      exact Fin.ext ((Nat.lt_one_iff.mp i.isLt).trans
        (Nat.lt_one_iff.mp j.isLt).symm)
  | nor u v w =>
      intro i j h
      change Fin 2 at i j
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · exact hi.trans hj.symm
        · have hj1 : j = 1 := Fin.eq_one_of_ne_zero j hj
          subst i
          subst j
          have huv : u = v := by simpa [inputAt] using h
          exact False.elim (hg.1 huv)
      · have hi1 : i = 1 := Fin.eq_one_of_ne_zero i hi
        by_cases hj : j = 0
        · subst i
          subst j
          have hvu : v = u := by simpa [inputAt] using h
          exact False.elim (hg.1 hvu.symm)
        · have hj1 : j = 1 := Fin.eq_one_of_ne_zero j hj
          exact hi1.trans hj1.symm

end PureGate

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- One consumer gate per wire, together with local distinctness, gives
one consumer *port* per wire. -/
theorem unique_input_port_of_wellFormed
    (hC : C.WellFormed) (v : Fin n) :
    ∃! slot : C.InputSlot, C.slotWire slot = v := by
  obtain ⟨g, hg, huniq⟩ := hC.2.2 v
  obtain ⟨i, hi⟩ :=
    (PureGate.mem_inputs_iff_inputAt (C.gate g) v).1 hg
  refine ⟨⟨g, i⟩, hi, ?_⟩
  rintro ⟨g', i'⟩ hi'
  have hg' : v ∈ (C.gate g').inputs :=
    (PureGate.mem_inputs_iff_inputAt (C.gate g') v).2 ⟨i', hi'⟩
  have hgg' : g' = g := huniq g' hg'
  subst g'
  have hii' : i' = i :=
    (PureGate.inputAt_injective (C.gate g) (hC.1 g))
      (hi'.trans hi.symm)
  subst i'
  rfl

/-- A single wire with a unique consumer gate and locally distinct
gate input ports has one unique ordered consumer port. This can be used
one wire class at a time before the global `WellFormed` theorem is ready. -/
theorem unique_input_port_of_unique_gate
    (hlocal : ∀ g, (C.gate g).WellFormed)
    (v : Fin n)
    (hgate : ∃! g : Fin gates, v ∈ (C.gate g).inputs) :
    ∃! slot : C.InputSlot, C.slotWire slot = v := by
  obtain ⟨g, hg, huniq⟩ := hgate
  obtain ⟨i, hi⟩ :=
    (PureGate.mem_inputs_iff_inputAt (C.gate g) v).1 hg
  refine ⟨⟨g, i⟩, hi, ?_⟩
  rintro ⟨g', i'⟩ hi'
  have hg' : v ∈ (C.gate g').inputs :=
    (PureGate.mem_inputs_iff_inputAt (C.gate g') v).2 ⟨i', hi'⟩
  have hgg' : g' = g := huniq g' hg'
  subst g'
  have hii' : i' = i :=
    (PureGate.inputAt_injective (C.gate g) (hlocal g))
      (hi'.trans hi.symm)
  subst i'
  rfl

/-- A single wire with a unique producer gate and locally distinct
output ports has one unique ordered producing port. -/
theorem unique_output_port_of_unique_gate
    (hlocal : ∀ g, (C.gate g).WellFormed)
    (v : Fin n)
    (hgate : ∃! g : Fin gates, v ∈ (C.gate g).outputs) :
    ∃! slot : C.OutputSlot, C.outputSlotWire slot = v := by
  obtain ⟨g, hg, huniq⟩ := hgate
  obtain ⟨i, hi⟩ :=
    (PureGate.mem_outputs_iff_outputAt (C.gate g) v).1 hg
  refine ⟨⟨g, i⟩, hi, ?_⟩
  rintro ⟨g', i'⟩ hi'
  have hg' : v ∈ (C.gate g').outputs :=
    (PureGate.mem_outputs_iff_outputAt (C.gate g') v).2 ⟨i', hi'⟩
  have hgg' : g' = g := huniq g' hg'
  subst g'
  have hii' : i' = i :=
    (PureGate.outputAt_injective (C.gate g) (hlocal g))
      (hi'.trans hi.symm)
  subst i'
  rfl

/-- The unique-port formulation is exactly the existing restricted
`WellFormed` condition, not an extra source assumption. -/
theorem wellFormed_iff_unique_ports :
    C.WellFormed ↔
      (∀ g, (C.gate g).WellFormed) ∧
      (∀ v : Fin n, ∃! slot : C.OutputSlot,
        C.outputSlotWire slot = v) ∧
      (∀ v : Fin n, ∃! slot : C.InputSlot,
        C.slotWire slot = v) := by
  constructor
  · intro hC
    exact ⟨hC.1,
      C.unique_output_port_of_producerWellFormed
        (C.producerWellFormed_of_wellFormed hC),
      C.unique_input_port_of_wellFormed hC⟩
  · rintro ⟨hlocal, hout, hin⟩
    exact C.wellFormed_of_unique_ports hlocal hout hin

end PureCircuit
end FairDivision.FE.Hardness
