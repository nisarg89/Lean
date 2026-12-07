import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetIncidence

/-!
# Exact local incoming neighborhoods of the FE threshold gadgets

These formulas are local to one gate. `thresholdGadgetEdges_target_aux_iff`
and `thresholdGadgetEdges_target_original_iff` transfer them to the full graph.
The original-target transfer requires the unique-producer source promise.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (g : Fin m) (x : ThresholdGadgetVertex n m)

theorem thresholdPurify_incoming_a (u v w : Fin n) :
    (x, thresholdAux g 0) ∈ thresholdGateEdges g (.purify u v w) ↔
      x = thresholdOriginal u := by
  simp [thresholdGateEdges, thresholdAux, thresholdOriginal]

theorem thresholdPurify_incoming_b (u v w : Fin n) :
    (x, thresholdAux g 1) ∈ thresholdGateEdges g (.purify u v w) ↔
      x = thresholdAux g 0 := by
  simp [thresholdGateEdges, thresholdAux, thresholdOriginal]

theorem thresholdPurify_incoming_d (u v w : Fin n) :
    (x, thresholdAux g 2) ∈ thresholdGateEdges g (.purify u v w) ↔
      x = thresholdAux g 1 := by
  simp [thresholdGateEdges, thresholdAux, thresholdOriginal]

theorem thresholdPurify_incoming_c (u v w : Fin n) :
    (x, thresholdAux g 3) ∈ thresholdGateEdges g (.purify u v w) ↔
      x ∈ ({thresholdOriginal u, thresholdAux g 1} :
        Finset (ThresholdGadgetVertex n m)) := by
  simp [thresholdGateEdges, thresholdAux, thresholdOriginal]

theorem thresholdPurify_incoming_output₁ (u v w : Fin n) (hvw : v ≠ w) :
    (x, thresholdOriginal v) ∈ thresholdGateEdges g (.purify u v w) ↔
      x = thresholdAux g 3 := by
  simp [thresholdGateEdges, thresholdAux, thresholdOriginal, hvw]

theorem thresholdPurify_incoming_output₂ (u v w : Fin n) (hvw : v ≠ w) :
    (x, thresholdOriginal w) ∈ thresholdGateEdges g (.purify u v w) ↔
      x = thresholdAux g 2 := by
  simp [thresholdGateEdges, thresholdAux, thresholdOriginal, hvw.symm]

theorem thresholdNot_incoming_output (u v : Fin n) :
    (x, thresholdOriginal v) ∈ thresholdGateEdges g (.neg u v) ↔
      x = thresholdOriginal u := by
  simp [thresholdGateEdges, thresholdUnusedCycle,
    thresholdAux, thresholdOriginal]

theorem thresholdNor_incoming_output (u v w : Fin n) :
    (x, thresholdOriginal w) ∈ thresholdGateEdges g (.nor u v w) ↔
      x ∈ ({thresholdOriginal u, thresholdOriginal v} :
        Finset (ThresholdGadgetVertex n m)) := by
  simp [thresholdGateEdges, thresholdUnusedCycle,
    thresholdAux, thresholdOriginal]

end FairDivision.FE.Hardness
