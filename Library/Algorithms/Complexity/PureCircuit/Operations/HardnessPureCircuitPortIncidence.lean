import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPorts

/-!
# A port-level criterion for one-producer/one-consumer circuits

The fanout and sink compilers will allocate each output port and input port
one wire name. The bookkeeping theorem below turns these two port bijections
into the `PureCircuit.WellFormed` predicate required by the FE threshold
bridge. Ordered ports matter: a NOR gate has two distinct input positions,
even though `PureGate.inputs` is represented as a finite set.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace PureGate

/-- A gate reads `u` exactly when one of its ordered input ports reads `u`. -/
theorem mem_inputs_iff_inputAt {n : ℕ} (g : PureGate n) (u : Fin n) :
    u ∈ g.inputs ↔ ∃ i : Fin g.inputArity, g.inputAt i = u := by
  cases g with
  | neg v w =>
      simp only [inputArity]
      constructor
      · intro h
        have hu : u = v := by simpa [inputs] using h
        exact ⟨0, by simpa [inputAt] using hu.symm⟩
      · rintro ⟨i, h⟩
        have hu : v = u := by simpa [inputAt] using h
        simpa [inputs] using hu.symm
  | nor v w z =>
      simp only [inputArity]
      constructor
      · intro h
        rcases (by simpa [inputs] using h : u = v ∨ u = w) with hv | hw
        · exact ⟨0, by simpa [inputAt] using hv.symm⟩
        · exact ⟨1, by simpa [inputAt] using hw.symm⟩
      · rintro ⟨i, h⟩
        by_cases hi : i.val = 0
        · have hv : u = v := by simpa [inputAt, hi] using h.symm
          simp [inputs, hv]
        · have hw : u = w := by simpa [inputAt, hi] using h.symm
          simp [inputs, hw]
  | purify v w z =>
      simp only [inputArity]
      constructor
      · intro h
        have hu : u = v := by simpa [inputs] using h
        exact ⟨0, by simpa [inputAt] using hu.symm⟩
      · rintro ⟨i, h⟩
        have hu : v = u := by simpa [inputAt] using h
        simpa [inputs] using hu.symm

/-- Number of ordered output ports of one gate. -/
def outputArity {n : ℕ} : PureGate n → ℕ
  | .neg _ _ => 1
  | .nor _ _ _ => 1
  | .purify _ _ _ => 2

/-- The wire written at an ordered output port. -/
def outputAt {n : ℕ} (g : PureGate n) : Fin g.outputArity → Fin n :=
  match g with
  | .neg _ v => fun _ => v
  | .nor _ _ w => fun _ => w
  | .purify _ v w => fun j => if j.val = 0 then v else w

/-- A gate writes `u` exactly when one of its ordered output ports does. -/
theorem mem_outputs_iff_outputAt {n : ℕ} (g : PureGate n) (u : Fin n) :
    u ∈ g.outputs ↔ ∃ i : Fin g.outputArity, g.outputAt i = u := by
  cases g with
  | neg v w =>
      simp only [outputArity]
      constructor
      · intro h
        have hu : u = w := by simpa [outputs] using h
        exact ⟨0, by simpa [outputAt] using hu.symm⟩
      · rintro ⟨i, h⟩
        have hu : w = u := by simpa [outputAt] using h
        simpa [outputs] using hu.symm
  | nor v w z =>
      simp only [outputArity]
      constructor
      · intro h
        have hu : u = z := by simpa [outputs] using h
        exact ⟨0, by simpa [outputAt] using hu.symm⟩
      · rintro ⟨i, h⟩
        have hu : z = u := by simpa [outputAt] using h
        simpa [outputs] using hu.symm
  | purify v w z =>
      simp only [outputArity]
      constructor
      · intro h
        rcases (by simpa [outputs] using h : u = w ∨ u = z) with hw | hz
        · exact ⟨0, by simpa [outputAt] using hw.symm⟩
        · exact ⟨1, by simpa [outputAt] using hz.symm⟩
      · rintro ⟨i, h⟩
        by_cases hi : i.val = 0
        · have hw : u = w := by simpa [outputAt, hi] using h.symm
          simp [outputs, hw]
        · have hz : u = z := by simpa [outputAt, hi] using h.symm
          simp [outputs, hz]

end PureGate

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- A gate index with one of its ordered output ports. -/
abbrev OutputSlot : Type :=
  Σ g : Fin gates, Fin (C.gate g).outputArity

/-- Wire written by an output port. -/
def outputSlotWire (slot : C.OutputSlot) : Fin n :=
  (C.gate slot.1).outputAt slot.2

/-- Every wire named by exactly one output port and exactly one input port
implies the original gate-level producer/consumer promise. This is the
structural theorem used after explicit collision-free allocation. -/
theorem wellFormed_of_unique_ports
    (hlocal : ∀ g, (C.gate g).WellFormed)
    (houtput : ∀ v : Fin n,
      ∃! slot : C.OutputSlot, C.outputSlotWire slot = v)
    (hinput : ∀ v : Fin n,
      ∃! slot : C.InputSlot, C.slotWire slot = v) :
    C.WellFormed := by
  refine ⟨hlocal, ?_, ?_⟩
  · intro v
    obtain ⟨s, hs, hu⟩ := houtput v
    refine ⟨s.1, ?_, ?_⟩
    · apply (PureGate.mem_outputs_iff_outputAt (C.gate s.1) v).2
      exact ⟨s.2, hs⟩
    · intro g hg
      obtain ⟨i, hi⟩ :=
        (PureGate.mem_outputs_iff_outputAt (C.gate g) v).1 hg
      have hsi : (⟨g, i⟩ : C.OutputSlot) = s := hu ⟨g, i⟩ hi
      exact congrArg Sigma.fst hsi
  · intro v
    obtain ⟨s, hs, hu⟩ := hinput v
    refine ⟨s.1, ?_, ?_⟩
    · apply (PureGate.mem_inputs_iff_inputAt (C.gate s.1) v).2
      exact ⟨s.2, hs⟩
    · intro g hg
      obtain ⟨i, hi⟩ :=
        (PureGate.mem_inputs_iff_inputAt (C.gate g) v).1 hg
      have hsi : (⟨g, i⟩ : C.InputSlot) = s := hu ⟨g, i⟩ hi
      exact congrArg Sigma.fst hsi

end PureCircuit
end FairDivision.FE.Hardness
