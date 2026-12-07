import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetIncomingSets
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdDecode

/-!
# Decode a solution of the explicit threshold graph

The graph-solution predicate supplies one threshold step at every numbered
vertex. Exact predecessor sets reduce those steps to the local NOT, NOR, and
PURIFY inequalities. The three-valued decoder then satisfies every gate of
the restricted Pure-Circuit. Machine serialization and running time remain
separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (C : PureCircuit n m)

theorem thresholdGraphSolution_pureCircuit
    (κ : ℝ) (z : Fin (n + m * 4) → ℝ)
    (hC : C.WellFormed) (hκ : κ < 1 / 6)
    (hsol : (thresholdGraphOfPureCircuit C).IsThresholdSolution κ z) :
    C.IsSolution (fun v =>
      thresholdDecode κ (z (thresholdGadgetVertexEquiv n m
        (thresholdOriginal v)))) := by
  intro g
  cases hg : C.gate g with
  | neg u v =>
      have hstep := thresholdGraph_step_of_solution C κ z hsol
        (thresholdOriginal v)
      rw [thresholdTypedInNeighbors_neg_output C g hC u v hg] at hstep
      simp only [Finset.sum_singleton] at hstep
      simpa [hg, PureGate.IsSatisfied] using
        (thresholdDecode_not_sound hκ hstep)
  | nor u v w =>
      have hgate : (PureGate.nor u v w).WellFormed := by
        simpa [hg] using hC.1 g
      have hgate' : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
        simpa [PureGate.WellFormed] using hgate
      have huv : u ≠ v := hgate'.1
      have hstep := thresholdGraph_step_of_solution C κ z hsol
        (thresholdOriginal w)
      rw [thresholdTypedInNeighbors_nor_output C g hC u v w hg] at hstep
      have hne : thresholdOriginal u ≠
          (thresholdOriginal v : ThresholdGadgetVertex n m) := by
        simp [thresholdOriginal, huv]
      simp [Finset.sum_insert, hne] at hstep
      have hu : 0 ≤ z (thresholdGadgetVertexEquiv n m
          (thresholdOriginal u)) :=
        (hsol.1 (thresholdGadgetVertexEquiv n m
          (thresholdOriginal u))).1
      have hv : 0 ≤ z (thresholdGadgetVertexEquiv n m
          (thresholdOriginal v)) :=
        (hsol.1 (thresholdGadgetVertexEquiv n m
          (thresholdOriginal v))).1
      simpa [hg, PureGate.IsSatisfied] using
        (thresholdDecode_nor_sound hκ hu hv hstep)
  | purify u v w =>
      have hgate : (PureGate.purify u v w).WellFormed := by
        simpa [hg] using hC.1 g
      have hgate' : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
        simpa [PureGate.WellFormed] using hgate
      have hvw : v ≠ w := hgate'.2.2
      have hua := thresholdGraph_step_of_solution C κ z hsol
        (thresholdAux g 0)
      rw [thresholdTypedInNeighbors_purify_a C g u v w hg] at hua
      simp only [Finset.sum_singleton] at hua
      have hab := thresholdGraph_step_of_solution C κ z hsol
        (thresholdAux g 1)
      rw [thresholdTypedInNeighbors_purify_b C g u v w hg] at hab
      simp only [Finset.sum_singleton] at hab
      have hbd := thresholdGraph_step_of_solution C κ z hsol
        (thresholdAux g 2)
      rw [thresholdTypedInNeighbors_purify_d C g u v w hg] at hbd
      simp only [Finset.sum_singleton] at hbd
      have hdw := thresholdGraph_step_of_solution C κ z hsol
        (thresholdOriginal w)
      rw [thresholdTypedInNeighbors_purify_output₂ C g hC u v w hvw hg] at hdw
      simp only [Finset.sum_singleton] at hdw
      have hubc := thresholdGraph_step_of_solution C κ z hsol
        (thresholdAux g 3)
      rw [thresholdTypedInNeighbors_purify_c C g u v w hg] at hubc
      simp [thresholdOriginal, thresholdAux] at hubc
      have hcv := thresholdGraph_step_of_solution C κ z hsol
        (thresholdOriginal v)
      rw [thresholdTypedInNeighbors_purify_output₁ C g hC u v w hvw hg] at hcv
      simp only [Finset.sum_singleton] at hcv
      simpa [hg, PureGate.IsSatisfied] using
        (thresholdDecode_purify_sound hκ hua hab hbd hdw hubc hcv)

end FairDivision.FE.Hardness
