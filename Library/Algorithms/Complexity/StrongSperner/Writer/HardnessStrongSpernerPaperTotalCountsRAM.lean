import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedLabelScalarSetupRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStepLimitRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterAssembly
import Mathlib.Tactic

/-!
# Physical label-stage and final paper-source wire/gate counts

All descriptor and serializer loops use the same public arithmetic
counts. This fixed straight-line RAM command computes the free/PURIFY
base, the nine-slot corrected Boolean block, the five-slot sorter,
and the final source word's wire/gate totals.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPaperTotalCountsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

private def v (s : String) : Expr := .var s
private def c (n : ℕ) : Expr := .lit n

def setupPaperTotalCounts : Com :=
  .seq (.assign "paper.qTwice"
      (.mul (c 2) (v "paper.q")))
    (.seq (.assign "paper.nmTwice"
        (.mul (c 2) (v "paper.nm")))
      (.seq (.assign "sorter.labelBase"
          (.add
            (.add (c 12) (v "paper.nmTwice"))
            (.mul (v "paper.nm")
              (v "paper.qTwice"))))
        (.seq (.assign "block.baseWires"
            (v "sorter.labelBase"))
          (.seq (.assign "paper.baseGates"
              (.add
                (.add (c 11) (v "paper.nmTwice"))
                (.mul (v "paper.nm")
                  (v "paper.q"))))
            (.seq (.assign "base.gate.count"
                (v "paper.baseGates"))
              (.seq (.assign "paper.boolGates"
                  (.mul (v "sorter.copy.limit")
                    (v "sorter.correctedGates")))
                (.seq (.assign "raw.gate.count"
                    (v "paper.boolGates"))
                  (.seq (.assign "paper.boolSlots"
                      (.mul (c 9)
                        (v "paper.boolGates")))
                    (.seq (.assign "sorter.oldWires"
                        (.add (v "sorter.labelBase")
                          (v "paper.boolSlots")))
                      (.seq (.assign "paper.labelGates"
                          (.add (v "paper.baseGates")
                            (v "paper.boolSlots")))
                        (.seq (.assign "sorter.fiveSteps"
                            (.mul (c 5)
                              (v "sorter.step.limit")))
                          (.seq (.assign "paper.sorterRows"
                              (.mul (v "source.N")
                                (v "sorter.fiveSteps")))
                            (.seq (.assign "source.wires"
                                (.add (v "sorter.oldWires")
                                  (v "paper.sorterRows")))
                              (.seq (.assign "source.gates"
                                  (.add (v "paper.labelGates")
                                    (v "paper.sorterRows")))
                                (.seq (.assign "source.gate.count"
                                    (v "source.gates"))
                                  (.seq (.assign "block.slot.count"
                                    (c 9))
                                  (.seq (.assign "sorter.slot.limit"
                                      (c 5))
                                    (.assign "sorter.zero"
                                      (c 0)))))))))))))))))))

private def baseWires (N M q : ℕ) : ℕ :=
  (12 + (N * M) * 2) + (N * M) * (q * 2)
private def baseGates (N M q : ℕ) : ℕ :=
  (11 + (N * M) * 2) + (N * M) * q

set_option maxHeartbeats 1600000 in
/-- The word-bound premises are the successive exact intermediate
values read or written by this straight-line physical program. -/
theorem setupPaperTotalCounts_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ)
    (hB : 12 < B)
    (hNB : N < B)
    (hNM : N * M < B)
    (hq : q < B)
    (hK : q + 1 < B)
    (hD : C.correctedUnaryGates < B)
    (hSteps : paperSorterSteps (q + 1) < B)
    (hQTwice : 2 * q < B)
    (hNMTwice : 2 * (N * M) < B)
    (hWireProduct : (N * M) * (2 * q) < B)
    (hWireBasePrefix : 12 + 2 * (N * M) < B)
    (hBaseWires : baseWires N M q < B)
    (hGateProduct : (N * M) * q < B)
    (hGateBasePrefix : 11 + 2 * (N * M) < B)
    (hBaseGates : baseGates N M q < B)
    (hBoolGates : (q + 1) * C.correctedUnaryGates < B)
    (hBoolSlots :
      9 * ((q + 1) * C.correctedUnaryGates) < B)
    (hLabelWires : C.labelStageWires q < B)
    (hLabelGates : C.labelStageGates q < B)
    (hFiveSteps : 5 * paperSorterSteps (q + 1) < B)
    (hSorterRows :
      N * (5 * paperSorterSteps (q + 1)) < B)
    (hFinalWires :
      C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5 < B)
    (hFinalGates :
      C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5 < B) :
    Spec B
      (fun σ =>
        σ.vars "source.N" = N ∧
        σ.vars "paper.nm" = N * M ∧
        σ.vars "paper.q" = q ∧
        σ.vars "sorter.copy.limit" = q + 1 ∧
        σ.vars "sorter.correctedGates" =
          C.correctedUnaryGates ∧
        σ.vars "sorter.step.limit" =
          paperSorterSteps (q + 1))
      setupPaperTotalCounts
      (fun _ τ =>
        τ.vars "sorter.labelBase" =
          baseWires N M q ∧
        τ.vars "block.baseWires" =
          baseWires N M q ∧
        τ.vars "paper.baseGates" =
          baseGates N M q ∧
        τ.vars "base.gate.count" =
          baseGates N M q ∧
        τ.vars "paper.boolGates" =
          (q + 1) * C.correctedUnaryGates ∧
        τ.vars "raw.gate.count" =
          (q + 1) * C.correctedUnaryGates ∧
        τ.vars "sorter.oldWires" =
          C.labelStageWires q ∧
        τ.vars "sorter.fiveSteps" =
          5 * paperSorterSteps (q + 1) ∧
        τ.vars "source.wires" =
          C.labelStageWires q +
            (N * paperSorterSteps (q + 1)) * 5 ∧
        τ.vars "source.gates" =
          C.labelStageGates q +
            (N * paperSorterSteps (q + 1)) * 5 ∧
        τ.vars "source.gate.count" =
          C.labelStageGates q +
            (N * paperSorterSteps (q + 1)) * 5 ∧
        τ.vars "block.slot.count" = 9 ∧
        τ.vars "sorter.slot.limit" = 5 ∧
        τ.vars "sorter.zero" = 0)
      70 := by
  intro σ ⟨hNσ, hNMσ, hqσ,
    hKσ, hDσ, hStepsσ⟩
  dsimp [setupPaperTotalCounts, v, c]
  run_vcg
  all_goals
    simp_all [v, c, baseWires, baseGates,
      StrongSpernerCircuit.labelStageWires,
      StrongSpernerCircuit.labelStageGates,
      Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] <;>
    omega

end StrongSpernerPaperTotalCountsRAM
end FairDivision.FE.Hardness
