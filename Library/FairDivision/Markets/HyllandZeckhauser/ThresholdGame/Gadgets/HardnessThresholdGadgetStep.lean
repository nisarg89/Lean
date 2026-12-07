import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetNeighbors

/-!
# Threshold steps from concrete gadget-graph solutions

The graph's numbered in-neighborhood sum is transported to the tagged finite
set. Subsequent gate proofs substitute the exact predecessor sets compiled in
`HardnessThresholdGadgetIncoming` and `CycleIncoming`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (C : PureCircuit n m)

theorem thresholdGraph_incoming_sum
    (f : Fin (n + m * 4) → ℝ)
    (y : ThresholdGadgetVertex n m) :
    ∑ u ∈ (thresholdGraphOfPureCircuit C).inNeighbors
        (thresholdGadgetVertexEquiv n m y), f u =
      ∑ x ∈ typedInNeighbors C y,
        f (thresholdGadgetVertexEquiv n m x) := by
  rw [thresholdGraph_inNeighbors_eq_map C y]
  simp

theorem thresholdGraph_step_of_solution
    (κ : ℝ) (z : Fin (n + m * 4) → ℝ)
    (hsol : (thresholdGraphOfPureCircuit C).IsThresholdSolution κ z)
    (y : ThresholdGadgetVertex n m) :
    thresholdStep κ
      (∑ x ∈ typedInNeighbors C y,
        z (thresholdGadgetVertexEquiv n m x))
      (z (thresholdGadgetVertexEquiv n m y)) := by
  have h := hsol.2 (thresholdGadgetVertexEquiv n m y)
  rw [thresholdGraph_incoming_sum C z y] at h
  exact h

end FairDivision.FE.Hardness
