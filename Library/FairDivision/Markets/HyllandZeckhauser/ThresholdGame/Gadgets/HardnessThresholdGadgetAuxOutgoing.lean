import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetLocalFilters

/-! An auxiliary slot's outgoing edges also belong to its address's gate. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (C : PureCircuit n m)

theorem thresholdGateEdges_source_aux
    (g h : Fin m) (s : Fin 4)
    (y : ThresholdGadgetVertex n m) (gate : PureGate n)
    (hedge : (thresholdAux g s, y) ∈ thresholdGateEdges h gate) :
    h = g := by
  cases gate <;>
    simp_all [thresholdGateEdges, thresholdUnusedCycle,
      thresholdOriginal, thresholdAux, Prod.mk.injEq] <;> aesop

theorem thresholdGadgetEdges_source_aux_iff
    (g : Fin m) (s : Fin 4) (y : ThresholdGadgetVertex n m) :
    (thresholdAux g s, y) ∈ thresholdGadgetEdges C ↔
      (thresholdAux g s, y) ∈ thresholdGateEdges g (C.gate g) := by
  constructor
  · intro hedge
    obtain ⟨h, hh⟩ :=
      (thresholdGadgetEdges_mem_iff C (thresholdAux g s) y).1 hedge
    have heq : h = g :=
      thresholdGateEdges_source_aux g h s y (C.gate h) hh
    subst h
    exact hh
  · exact thresholdGateEdge_mem C g (thresholdAux g s) y

theorem thresholdTypedOutNeighbors_aux_eq
    (g : Fin m) (s : Fin 4) :
    typedOutNeighbors C (thresholdAux g s) =
      Finset.univ.filter (fun y : ThresholdGadgetVertex n m =>
        (thresholdAux g s, y) ∈ thresholdGateEdges g (C.gate g)) := by
  ext y
  simpa [typedOutNeighbors] using
    (thresholdGadgetEdges_source_aux_iff C g s y)

end FairDivision.FE.Hardness
