import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetNeighbors

/-! Exact predecessor of each reserved slot in the unused four-cycle. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (g : Fin m) (x : ThresholdGadgetVertex n m)

theorem thresholdUnusedCycle_incoming_0 :
    (x, thresholdAux g 0) ∈ thresholdUnusedCycle g ↔
      x = thresholdAux g 3 := by
  simp [thresholdUnusedCycle, thresholdAux]

theorem thresholdUnusedCycle_incoming_1 :
    (x, thresholdAux g 1) ∈ thresholdUnusedCycle g ↔
      x = thresholdAux g 0 := by
  simp [thresholdUnusedCycle, thresholdAux]

theorem thresholdUnusedCycle_incoming_2 :
    (x, thresholdAux g 2) ∈ thresholdUnusedCycle g ↔
      x = thresholdAux g 1 := by
  simp [thresholdUnusedCycle, thresholdAux]

theorem thresholdUnusedCycle_incoming_3 :
    (x, thresholdAux g 3) ∈ thresholdUnusedCycle g ↔
      x = thresholdAux g 2 := by
  simp [thresholdUnusedCycle, thresholdAux]

end FairDivision.FE.Hardness
