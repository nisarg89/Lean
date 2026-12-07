import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetGraph

/-!
# Incidence interface for the FE threshold-gadget graph

These lemmas separate graph enumeration from the local threshold inequalities.
The later source decoder needs exact incoming-neighbor sets at each auxiliary
and original output vertex, then transports the corresponding sums through
`thresholdGadgetVertexEquiv`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (C : PureCircuit n m)

theorem thresholdGadgetEdges_mem_iff
    (x y : ThresholdGadgetVertex n m) :
    (x, y) ∈ thresholdGadgetEdges C ↔
      ∃ g : Fin m, (x, y) ∈ thresholdGateEdges g (C.gate g) := by
  simp [thresholdGadgetEdges]

theorem thresholdGateEdge_mem
    (g : Fin m) (x y : ThresholdGadgetVertex n m)
    (h : (x, y) ∈ thresholdGateEdges g (C.gate g)) :
    (x, y) ∈ thresholdGadgetEdges C := by
  exact (thresholdGadgetEdges_mem_iff C x y).2 ⟨g, h⟩

theorem thresholdGraph_edge_iff
    (x y : ThresholdGadgetVertex n m) :
    (thresholdGraphOfPureCircuit C).edge
        (thresholdGadgetVertexEquiv n m x)
        (thresholdGadgetVertexEquiv n m y) = true ↔
      (x, y) ∈ thresholdGadgetEdges C := by
  simp [thresholdGraphOfPureCircuit]

/-- An edge entering an auxiliary slot belongs to that same gate's gadget. -/
theorem thresholdGateEdges_target_aux
    (g h : Fin m) (s : Fin 4)
    (x : ThresholdGadgetVertex n m) (gate : PureGate n)
    (hedge : (x, thresholdAux g s) ∈ thresholdGateEdges h gate) :
    h = g := by
  cases gate <;>
    simp_all [thresholdGateEdges, thresholdUnusedCycle,
      thresholdOriginal, thresholdAux, Prod.mk.injEq] <;> aesop

/-- An edge entering an original vertex comes from a gate that writes it. -/
theorem thresholdGateEdges_target_original
    (g : Fin m) (v : Fin n)
    (x : ThresholdGadgetVertex n m) (gate : PureGate n)
    (hedge : (x, thresholdOriginal v) ∈ thresholdGateEdges g gate) :
    v ∈ gate.outputs := by
  cases gate <;>
    simp_all [thresholdGateEdges, thresholdUnusedCycle,
      thresholdOriginal, thresholdAux, PureGate.outputs] <;> aesop


/-- Every edge entering an auxiliary slot is contributed by its own gate. -/
theorem thresholdGadgetEdges_target_aux_iff
    (g : Fin m) (s : Fin 4) (x : ThresholdGadgetVertex n m) :
    (x, thresholdAux g s) ∈ thresholdGadgetEdges C ↔
      (x, thresholdAux g s) ∈ thresholdGateEdges g (C.gate g) := by
  constructor
  · intro hedge
    obtain ⟨h, hh⟩ :=
      (thresholdGadgetEdges_mem_iff C x (thresholdAux g s)).1 hedge
    have heq : h = g :=
      thresholdGateEdges_target_aux g h s x (C.gate h) hh
    subst h
    exact hh
  · exact thresholdGateEdge_mem C g x (thresholdAux g s)

/-- The unique producer controls every edge entering an original node. -/
theorem thresholdGadgetEdges_target_original_iff
    (hC : C.WellFormed) (g : Fin m) (v : Fin n)
    (hgv : v ∈ (C.gate g).outputs)
    (x : ThresholdGadgetVertex n m) :
    (x, thresholdOriginal v) ∈ thresholdGadgetEdges C ↔
      (x, thresholdOriginal v) ∈ thresholdGateEdges g (C.gate g) := by
  obtain ⟨_, hproducer, _⟩ := hC
  obtain ⟨g₀, _, hunique⟩ := hproducer v
  constructor
  · intro hedge
    obtain ⟨h, hh⟩ :=
      (thresholdGadgetEdges_mem_iff C x (thresholdOriginal v)).1 hedge
    have hhv : v ∈ (C.gate h).outputs :=
      thresholdGateEdges_target_original h v x (C.gate h) hh
    have heq : h = g := (hunique h hhv).trans (hunique g hgv).symm
    subst h
    exact hh
  · exact thresholdGateEdge_mem C g x (thresholdOriginal v)

end FairDivision.FE.Hardness
