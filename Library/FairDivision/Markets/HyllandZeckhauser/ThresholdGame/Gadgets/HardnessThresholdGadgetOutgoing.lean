import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetIncoming

/-!
# Outgoing incidence for the FE threshold gadget graph

The original-node argument uses the restricted Pure-Circuit promise that each
node is read by exactly one gate. Combined with the incoming ownership result,
this isolates the finite degree proof from the numerical threshold rules.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (C : PureCircuit n m)

/-- Every edge leaving an original node belongs to a gate reading that node. -/
theorem thresholdGateEdges_source_original
    (g : Fin m) (v : Fin n)
    (y : ThresholdGadgetVertex n m) (gate : PureGate n)
    (hedge : (thresholdOriginal v, y) ∈ thresholdGateEdges g gate) :
    v ∈ gate.inputs := by
  cases gate <;>
    simp_all [thresholdGateEdges, thresholdUnusedCycle,
      thresholdOriginal, thresholdAux, PureGate.inputs] <;> aesop

/-- The unique consumer controls every edge leaving an original node. -/
theorem thresholdGadgetEdges_source_original_iff
    (hC : C.WellFormed) (g : Fin m) (v : Fin n)
    (hgv : v ∈ (C.gate g).inputs)
    (y : ThresholdGadgetVertex n m) :
    (thresholdOriginal v, y) ∈ thresholdGadgetEdges C ↔
      (thresholdOriginal v, y) ∈ thresholdGateEdges g (C.gate g) := by
  obtain ⟨_, _, hconsumer⟩ := hC
  obtain ⟨g₀, _, hunique⟩ := hconsumer v
  constructor
  · intro hedge
    obtain ⟨h, hh⟩ :=
      (thresholdGadgetEdges_mem_iff C (thresholdOriginal v) y).1 hedge
    have hhv : v ∈ (C.gate h).inputs :=
      thresholdGateEdges_source_original h v y (C.gate h) hh
    have heq : h = g := (hunique h hhv).trans (hunique g hgv).symm
    subst h
    exact hh
  · exact thresholdGateEdge_mem C g (thresholdOriginal v) y

end FairDivision.FE.Hardness
