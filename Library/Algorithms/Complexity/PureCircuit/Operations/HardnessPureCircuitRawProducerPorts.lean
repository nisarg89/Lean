import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitPortIncidence

/-!
# The raw producer promise at the ordered-port level

DFHM's raw source guarantees exactly one producing *gate* for each wire.
Because a well-formed PURIFY gate has distinct output wires, this implies
exactly one producing *output port*. This fact feeds the tagged fanout
allocation: the old output ports are already a bijection with old wires.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace PureGate

/-- Distinct output ports of a locally well-formed gate write distinct
wires. The only nontrivial case is PURIFY's two outputs. -/
theorem outputAt_injective {n : ℕ} (g : PureGate n)
    (hg : g.WellFormed) : Function.Injective g.outputAt := by
  cases g with
  | neg u v =>
      intro i j _
      change Fin 1 at i j
      exact Subsingleton.elim i j
  | nor u v w =>
      intro i j _
      change Fin 1 at i j
      exact Subsingleton.elim i j
  | purify u v w =>
      intro i j h
      change Fin 2 at i j
      have hi : i.val < 2 := i.isLt
      have hj : j.val < 2 := j.isLt
      change (if i.val = 0 then v else w) =
        (if j.val = 0 then v else w) at h
      apply Fin.ext
      by_cases hi0 : i.val = 0
      · by_cases hj0 : j.val = 0
        · exact hi0.trans hj0.symm
        · have hvw : v = w := by
            simpa only [if_pos hi0, if_neg hj0] using h
          exact False.elim (hg.2.2 hvw)
      · by_cases hj0 : j.val = 0
        · have hwv : w = v := by
            simpa only [if_neg hi0, if_pos hj0] using h
          exact False.elim (hg.2.2 hwv.symm)
        · omega

end PureGate

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The raw one-producer promise upgrades to a unique indexed output port. -/
theorem unique_output_port_of_producerWellFormed
    (hC : C.ProducerWellFormed) (v : Fin n) :
    ∃! slot : C.OutputSlot, C.outputSlotWire slot = v := by
  obtain ⟨g, hg, huniq⟩ := hC.2 v
  obtain ⟨i, hi⟩ :=
    (PureGate.mem_outputs_iff_outputAt (C.gate g) v).1 hg
  refine ⟨⟨g, i⟩, hi, ?_⟩
  rintro ⟨g', i'⟩ hi'
  have hg' : v ∈ (C.gate g').outputs :=
    (PureGate.mem_outputs_iff_outputAt (C.gate g') v).2 ⟨i', hi'⟩
  have hgg' : g' = g := huniq g' hg'
  subst g'
  have hii' : i' = i :=
    (PureGate.outputAt_injective (C.gate g) (hC.1 g))
      (hi'.trans hi.symm)
  subst i'
  rfl

end PureCircuit
end FairDivision.FE.Hardness
