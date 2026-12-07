import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetAuxOutgoing

/-!
# Admissibility reduction for the FE threshold gadget graph

The theorem here is a transport adapter: finite degree bounds on tagged gadget
vertices imply the exact numbered-graph admissibility promise. The local
bounds themselves must be derived from the gate tables and the restricted
Pure-Circuit producer/consumer promise; they are not assumed at the final
source-hardness endpoint.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (C : PureCircuit n m)

theorem thresholdGraph_admissible_of_typed_bounds
    (hpositive : 0 < n + m * 4)
    (hin : ∀ y : ThresholdGadgetVertex n m,
      (typedInNeighbors C y).card ≤ 2)
    (hout : ∀ x : ThresholdGadgetVertex n m,
      1 ≤ (typedOutNeighbors C x).card ∧
        (typedOutNeighbors C x).card ≤ 2) :
    (thresholdGraphOfPureCircuit C).IsAdmissible := by
  refine ⟨hpositive, ?_, ?_⟩
  · intro v
    let y := (thresholdGadgetVertexEquiv n m).symm v
    have hv : thresholdGadgetVertexEquiv n m y = v :=
      (thresholdGadgetVertexEquiv n m).apply_symm_apply v
    rw [← hv, thresholdGraph_inNeighbors_card C y]
    exact hin y
  · intro v
    let x := (thresholdGadgetVertexEquiv n m).symm v
    have hv : thresholdGadgetVertexEquiv n m x = v :=
      (thresholdGadgetVertexEquiv n m).apply_symm_apply v
    rw [← hv, thresholdGraph_outNeighbors_card C x]
    exact hout x

end FairDivision.FE.Hardness
