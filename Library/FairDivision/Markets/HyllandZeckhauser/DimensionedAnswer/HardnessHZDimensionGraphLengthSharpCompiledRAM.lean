import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthSharpAllWordInitial
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import Lax109476Proofs.RamTransfer
import Lax109476Proofs.RamAutomaticLayout
import Mathlib.Tactic

/-!
# Branch-exact compiled dimension-carried HZ answer RAM

The command and automatic layout are fixed independently of source
circuit and HZ answer. The selected zero, admitted, or rejected initial run
compiles to an exact numeric two-dimension writer request at every
sufficient simulation width.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthAllWordInitial

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile
open HZDimensionGraphLengthDecoderRAM
open HZDimensionGraphLengthAllWordSelector
open HZAllBooleanSourceAnswerRAM

variable (s : ThresholdMarketScale)

/-- One automatic layout for the fixed dimension-carried decoder. -/
def allWordDimensionAnswerLayout : Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    (dimensionGraphLengthGuardedDecoder s)

def allWordDimensionAnswerProgram :
    Lax808846.Ram.Program :=
  compileProgram (allWordDimensionAnswerLayout s)
    (dimensionGraphLengthGuardedDecoder s)

/-- Exact compiled output on every Boolean source and HZ answer word. -/
theorem sharpDimensionAnswerProgram_runsTo_atWidth
    (source bits : List Bool) (w : ℕ)
    (hw : Nat.size
        (s.allWordDimensionAnswerBound source bits) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        (allWordDimensionAnswerLayout s) ≤ w) :
    let y := allWordDimensionGraphLengthPayload source bits
    ∃ t ≤ (allWordDimensionAnswerLayout s).const *
        s.sharpDimensionAnswerTime source bits + 1,
      Lax808846.Ram.RunsTo w
        (allWordDimensionAnswerProgram s)
        (y.length :: y)
        (s.allWordDimensionAnswerWords source bits) t := by
  let y := allWordDimensionGraphLengthPayload source bits
  let B := s.allWordDimensionAnswerBound source bits
  let W := Nat.size B
  obtain ⟨τ, hsource, hout⟩ :=
    s.sharpDimensionAnswer_initial_run source bits
  have hpow : B < 2 ^ W := Nat.lt_size_self B
  have hB : 0 < B := by
    dsimp [B, allWordDimensionAnswerBound]
    omega
  have hW : 0 < W := Nat.size_pos.mpr hB
  have hfit : (allWordDimensionAnswerLayout s).FitsWords
      (2 ^ W) w :=
    Lax109476Proofs.RamTransfer.layout_fits hW hw
  have hinputB : ∀ u ∈ y.length :: y, u < B :=
    s.allWordDimensionAnswerInput_bounded source bits
  have hinputW : ∀ u ∈ y.length :: y, u < 2 ^ W := by
    intro u hu
    exact (hinputB u hu).trans hpow
  have hsourceW : Run (2 ^ W)
      (dimensionGraphLengthGuardedDecoder s)
      (initEnv (s.sourceAnswerExt source)
        (y.length :: y)) τ
      (s.sharpDimensionAnswerTime source bits) :=
    IMPWordBoundMonotone.Run.monoBound hpow.le hsource
  obtain ⟨k, hk, hbig⟩ := hsourceW
  obtain ⟨t, ht, hcompiled⟩ :=
    Lax808846Proofs.Simulation.compileProgram_runsTo
      hfit
      (Lax109476Proofs.RamAutomaticLayout.layout_ok
        (dimensionGraphLengthGuardedDecoder s))
      hinputW hbig
  refine ⟨t, ?_, ?_⟩
  · exact ht.trans
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hk) 1)
  · simpa [allWordDimensionAnswerProgram,
      allWordDimensionAnswerLayout, y, hout] using
      hcompiled

end HZDimensionGraphLengthAllWordInitial

namespace ThresholdMarketScale
export HZDimensionGraphLengthAllWordInitial
  (allWordDimensionAnswerLayout allWordDimensionAnswerProgram sharpDimensionAnswerProgram_runsTo_atWidth)
end ThresholdMarketScale

end FairDivision.FE.Hardness
