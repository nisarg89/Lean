import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetAdmissible
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdRationalDecode

/-!
# Mathematical Pure-Circuit-to-threshold-graph bridge

For every nonempty restricted Pure-Circuit, the explicit four-slot gadget
produces an admissible threshold graph. Every rational threshold solution of
that graph decodes to a solution of the source circuit. A PPAD reduction still
requires word serialization and an FP running-time proof for both maps, plus
a kernel-checked PPAD-hardness theorem for the restricted Pure-Circuit source.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (C : PureCircuit n m)

theorem thresholdGadget_mathematicalReduction
    (hpositive : 0 < n + m * 4) (hC : C.WellFormed) :
    (thresholdGraphOfPureCircuit C).IsAdmissible ∧
    ∀ z : Fin (n + m * 4) → ℚ,
      (thresholdGraphOfPureCircuit C).IsRationalThresholdSolution
        thresholdTolerance z →
      C.IsSolution (fun v =>
        thresholdDecodeRational thresholdTolerance
          (z (thresholdGadgetVertexEquiv n m (thresholdOriginal v)))) := by
  exact ⟨thresholdGraphOfPureCircuit_isAdmissible C hpositive hC,
    fun z hz => thresholdRationalGraphSolution_pureCircuit C z hC hz⟩

end FairDivision.FE.Hardness
