import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphWordAnswerInitialRAM
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import Lax109476Proofs.RamTransfer
import Lax109476Proofs.RamAutomaticLayout

/-!
# Fixed compiled RAM for the public graph-word HZ answer stage

The source-language initial-run theorem is transferred to the one
input-independent release layout. Its physical input is exactly the
numeric payload emitted by the packed circuit-gadget stage, preceded by
the ordinary RAM input length word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGraphWordPreprocessorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile
open ThresholdMarketScale

/-- At the fixed release scale, the compiled program itself is one
fixed finite RAM program. -/
def releaseGraphHZAnswerProgram : Lax808846.Ram.Program :=
  compileProgram releaseGraphHZAnswerLayout
    releaseGraphHZAnswerReductionRAM

/-- The exact source cost of graph preprocessing plus the all-word
HZ answer decoder. -/
def graphHZAnswerSourceCost
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (bits : List Bool) : ℕ :=
  (3 + (((9 * (Nat.size n + 1) + 8) +
    (25 * Nat.size n + 22) + 2 + 4) +
    (12 * (n * n) + 6) + 2 +
    (graphMarketTablesCost s n +
      (12 * (n * n) + 10)) + 13)) +
    (((11 * s.marketSize G + 9) +
      (19 * n + 6) + 24) +
      (500 * bits.length +
        500 * (s.marketSize G * s.marketSize G +
          s.marketSize G) + 100 +
        ((s.vertexInstructionBudget
          (s.hzAnswerMachineHeight bits) + 4) * n + 6) +
        20))

/-- Every sufficiently wide compiled RAM run has the same exact
threshold-answer output. -/
theorem releaseGraphHZAnswerRAM_runsTo_atWidth
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible)
    (bits : List Bool) (w : ℕ)
    (hw : Nat.size
        (graphHZAnswerWordBound
          claimThreeReleaseScale G hG bits) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        releaseGraphHZAnswerLayout ≤ w) :
    let x := graphHZPhysicalPayload G bits
    ∃ t ≤ releaseGraphHZAnswerLayout.const *
        graphHZAnswerSourceCost
          claimThreeReleaseScale G bits + 1,
      Lax808846.Ram.RunsTo w
        releaseGraphHZAnswerProgram
        (x.length :: x)
        (LiteralBitEmitterRAM.bitWords
          (offsetHZToThresholdAnswerWord
            claimThreeReleaseScale
            (thresholdGraphBits G, bits))) t := by
  let s := claimThreeReleaseScale
  let x := graphHZPhysicalPayload G bits
  let B := graphHZAnswerWordBound s G hG bits
  let W := Nat.size B
  obtain ⟨τ, hrun, hout⟩ :=
    graphHZAnswer_initial_run s G hG bits
  have hpow : B < 2 ^ W := Nat.lt_size_self B
  have hW : 0 < W := by
    apply Nat.size_pos.mpr
    change 0 < s.marketWriterWordBound G + s.hzAnswerWordBound G bits + x.length + 10
    omega
  have hfit : releaseGraphHZAnswerLayout.FitsWords
      (2 ^ W) w :=
    Lax109476Proofs.RamTransfer.layout_fits hW hw
  have hinputB : ∀ u ∈ x.length :: x, u < B := graphHZInitialInput_bounded s G hG bits
  have hrunW : Run (2 ^ W)
      releaseGraphHZAnswerReductionRAM
      (initEnv (graphHZAnswerExt s G)
        (x.length :: x)) τ
      (graphHZAnswerSourceCost s G bits) := by
    simpa [graphHZAnswerSourceCost,
      releaseGraphHZAnswerReductionRAM,
      s, x, B] using
      IMPWordBoundMonotone.Run.monoBound
        hpow.le hrun
  obtain ⟨k, hk, hbs⟩ := hrunW
  obtain ⟨t, ht, hmachine⟩ :=
    Lax808846Proofs.Simulation.compileProgram_runsTo
      hfit releaseGraphHZAnswerLayout_ok
      (fun u hu =>
        (hinputB u hu).trans_le hpow.le)
      hbs
  refine ⟨t, ?_, ?_⟩
  · exact ht.trans
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hk) 1)
  · simpa [releaseGraphHZAnswerProgram,
      releaseGraphHZAnswerLayout, hout,
      s, x] using hmachine

end HZGraphWordPreprocessorRAM
end FairDivision.FE.Hardness
