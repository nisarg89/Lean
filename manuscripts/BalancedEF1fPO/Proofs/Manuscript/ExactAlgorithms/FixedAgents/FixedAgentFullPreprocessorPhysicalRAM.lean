import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentPreprocessorExtentData
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentFullPreprocessorFinalRAM
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Witnesses.SparseSelectedMinorPhysicalLengthCore

/-!
# Physical valuation-only FE preprocessor RAM program

The pinned RAM-to-Turing simulation passes a length-prefixed word tape
to `initEnv`. The three-instruction prefix reader restores the logical
input before the counted preprocessor. This file fixes the six physical
rational-array extents and states the full initial-environment Spec.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The physical program consumes its input length word, then runs the
same fixed-n valuation preprocessor for every item count. -/
def fixedAgentFullPhysicalPreprocessor (n : ℕ) : Com :=
  .seq sparseReadPhysicalLength
    (fixedAgentFullOrdinaryPreprocessor n)

/-- Exact physical-input execution and output, with all input and
array-state premises discharged by the fixed `initEnv` layout. -/
theorem fixedAgentFullPhysicalPreprocessor_spec
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) :
    let L := rationalTableInputBits v
    let M := fixedAgentProductScaleM L
    let B := fixedAgentFullPreprocessorBase v
    Spec B
      (fun σ => σ = initEnv
        (fixedAgentPreprocessorExtent (n * m))
        (fixedAgentValuationPhysicalTape v))
      (fixedAgentFullPhysicalPreprocessor n)
      (fun _ τ =>
        τ.out =
          sparseFEOrdinaryWordTape
            (fixedAgentProductCenter v)
            (fixedAgentEtaQ n m
              (rationalTableValueBound
                (fixedAgentProductScaledValues v))) ∧
        τ.inp = [])
      (3 + (((36 * (n * m) + 32) + 2 +
        ((13 * (n * m) + 8) + 2 +
          ((72 * M.size + 135) * (n * m) + 26))) +
        (16 * (n * m) + 10) +
        (24 * (n + 1) + 206) +
        (33 * (n * m) + 45))) := by
  dsimp
  let B := fixedAgentFullPreprocessorBase v
  let ext := fixedAgentPreprocessorExtent (n * m)
  let x := fixedAgentValuationWordTape v
  have hB : 0 < B :=
    Nat.zero_lt_one.trans (fixedAgentFullPreprocessorBase_numeric v).1
  have hPrefix := sparseReadPhysicalLength_spec
    B ext x hB
  have hCore := fixedAgentFullOrdinaryPreprocessor_finalRAM_spec
    hn v
  intro σ hInit
  have hPhysical : σ = initEnv ext (x.length :: x) := by
    simpa [ext, x, fixedAgentValuationPhysicalTape]
      using hInit
  obtain ⟨υ, hrPrefix, hInitυ⟩ :=
    hPrefix σ hPhysical
  have hCorePre :
      υ.inp = fixedAgentValuationWordTape v ∧
      υ.arrs "fe.reference.s" = List.replicate (n * m) 0 ∧
      υ.arrs "fe.reference.n" = List.replicate (n * m) 0 ∧
      υ.arrs "fe.reference.d" = List.replicate (n * m) 0 ∧
      (υ.arrs "fe.scaled.s").length = n * m ∧
      (υ.arrs "fe.scaled.n").length = n * m ∧
      (υ.arrs "fe.scaled.d").length = n * m := by
    simp [hInitυ, initEnv,
      fixedAgentPreprocessorExtent,
      x, ext]
  obtain ⟨τ, hrCore, houtCore, hInpCore⟩ :=
    hCore υ hCorePre
  have hInitialOut : υ.out = [] := by
    simp [hInitυ, initEnv]
  refine ⟨τ, ?_, ?_, hInpCore⟩
  · simpa [fixedAgentFullPhysicalPreprocessor,
      Nat.add_assoc] using hrPrefix.seq hrCore
  · simpa [hInitialOut] using houtCore

end FairDivision.FE
