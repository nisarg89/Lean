import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetOutgoing

/-! Local outgoing neighborhoods for the FE threshold graph gadgets. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (g : Fin m) (y : ThresholdGadgetVertex n m)

theorem thresholdNot_outgoing (u v : Fin n) :
    (thresholdOriginal u, y) ∈ thresholdGateEdges g (.neg u v) ↔
      y = thresholdOriginal v := by
  simp [thresholdGateEdges, thresholdUnusedCycle,
    thresholdOriginal, thresholdAux]

theorem thresholdNor_outgoing_left (u v w : Fin n) :
    (thresholdOriginal u, y) ∈ thresholdGateEdges g (.nor u v w) ↔
      y = thresholdOriginal w := by
  simp [thresholdGateEdges, thresholdUnusedCycle,
    thresholdOriginal, thresholdAux]

theorem thresholdNor_outgoing_right (u v w : Fin n) :
    (thresholdOriginal v, y) ∈ thresholdGateEdges g (.nor u v w) ↔
      y = thresholdOriginal w := by
  simp [thresholdGateEdges, thresholdUnusedCycle,
    thresholdOriginal, thresholdAux]

theorem thresholdPurify_outgoing_input (u v w : Fin n) :
    (thresholdOriginal u, y) ∈ thresholdGateEdges g (.purify u v w) ↔
      y ∈ ({thresholdAux g 0, thresholdAux g 3} :
        Finset (ThresholdGadgetVertex n m)) := by
  simp [thresholdGateEdges, thresholdOriginal, thresholdAux]

theorem thresholdPurify_outgoing_a (u v w : Fin n) :
    (thresholdAux g 0, y) ∈ thresholdGateEdges g (.purify u v w) ↔
      y = thresholdAux g 1 := by
  simp [thresholdGateEdges, thresholdOriginal, thresholdAux]

theorem thresholdPurify_outgoing_b (u v w : Fin n) :
    (thresholdAux g 1, y) ∈ thresholdGateEdges g (.purify u v w) ↔
      y ∈ ({thresholdAux g 2, thresholdAux g 3} :
        Finset (ThresholdGadgetVertex n m)) := by
  simp [thresholdGateEdges, thresholdOriginal, thresholdAux]

theorem thresholdPurify_outgoing_d (u v w : Fin n) :
    (thresholdAux g 2, y) ∈ thresholdGateEdges g (.purify u v w) ↔
      y = thresholdOriginal w := by
  simp [thresholdGateEdges, thresholdOriginal, thresholdAux]

theorem thresholdPurify_outgoing_c (u v w : Fin n) :
    (thresholdAux g 3, y) ∈ thresholdGateEdges g (.purify u v w) ↔
      y = thresholdOriginal v := by
  simp [thresholdGateEdges, thresholdOriginal, thresholdAux]

theorem thresholdUnusedCycle_outgoing_0 :
    (thresholdAux g 0, y) ∈ thresholdUnusedCycle g ↔
      y = thresholdAux g 1 := by
  simp [thresholdUnusedCycle, thresholdAux]

theorem thresholdUnusedCycle_outgoing_1 :
    (thresholdAux g 1, y) ∈ thresholdUnusedCycle g ↔
      y = thresholdAux g 2 := by
  simp [thresholdUnusedCycle, thresholdAux]

theorem thresholdUnusedCycle_outgoing_2 :
    (thresholdAux g 2, y) ∈ thresholdUnusedCycle g ↔
      y = thresholdAux g 3 := by
  simp [thresholdUnusedCycle, thresholdAux]

theorem thresholdUnusedCycle_outgoing_3 :
    (thresholdAux g 3, y) ∈ thresholdUnusedCycle g ↔
      y = thresholdAux g 0 := by
  simp [thresholdUnusedCycle, thresholdAux]

end FairDivision.FE.Hardness
