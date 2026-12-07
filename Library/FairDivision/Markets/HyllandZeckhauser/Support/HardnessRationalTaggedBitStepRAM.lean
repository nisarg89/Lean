import Algorithms.Complexity.WordPrograms.HardnessNatHeaderBinaryStepRAM

/-!
# Costed three-bit rational alphabet writer: one binary digit

The FE rational entry format sends a natural-number bit through one of two
tagged alphabet tracks. A fixed IMP+ command writes `1, tag, bit` for the
current low-order digit, then halves the integer. This reuses the verified
ordinary binary-step command.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalTaggedBitStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM NatHeaderBinaryStepRAM

/-- Write the tagged prefix, then the current low binary digit. -/
def emitTaggedBitStep (tag : Bool) : Com :=
  .seq (emitLiteralBits [true, tag]) emitBinaryStep

/-- One tagged-symbol step appends exactly three Boolean words to the IMP+
output tape, at 19 instructions. -/
theorem emitTaggedBitStep_spec (B v : ℕ) (tag : Bool)
    (hB : 2 < B) (hvB : v < B) :
    Spec B (fun σ => σ.vars "hdr.v" = v)
      (emitTaggedBitStep tag)
      (fun σ τ =>
        τ.vars "hdr.v" = v / 2 ∧
        τ.out = σ.out ++ bitWords [true, tag, v.bodd])
      19 := by
  intro σ hσv
  obtain ⟨υ, hprefix, hprefixOut⟩ :=
    emitLiteralBits_run B (by omega) [true, tag] σ
  have hυv : υ.vars "hdr.v" = v := by
    rw [hprefix.frame_var "hdr.v" (by simp [emitLiteralBits, Com.wvars])]
    exact hσv
  obtain ⟨τ, hstep, hτv, hτout⟩ :=
    emitBinaryStep_spec B v hB hvB υ hυv
  refine ⟨τ, ?_, hτv, ?_⟩
  · simpa [emitTaggedBitStep] using hprefix.seq hstep
  · rw [hτout, hprefixOut, lowBitWord_eq_remainder]
    simp [bitWords, bitWord, List.append_assoc]

end RationalTaggedBitStepRAM
end FairDivision.FE.Hardness
