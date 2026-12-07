import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicFrameSentinelTailPackRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeNatHeaderRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeMachineTimeBoundary
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Fixed public Boolean-frame to numeric answer-payload machine

The public paired Boolean word is `[source-length header, source, HZ
answer]`. The existing typed graph/HZ machine reads `[source,
fixed numeric sentinel cell, HZ answer]` as natural words. This single fixed IMP+
program performs precisely that conversion for every genuine outer
frame, even when the source circuit or HZ answer itself is malformed.
The self-delimiting header reader is the already written safe parser.

A total physical run for a malformed *outer* frame and the finite
word-RAM/TM2 polynomial transfer remain separate obligations. The
canonical-frame run below does not claim either of them.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicFrameSentinelNumericRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM
open CircuitSafeNatHeaderRAM
open HZPublicFrameSentinelTailPackRAM

/-- The one fixed physical program for the public frame conversion. -/
def publicFrameToSentinelNumericRAM : Com :=
  .seq startInput
    (.seq readSafeNatHeader
      packSplitSourceSentinel)

/-- Exact numeric tape equation for the public pair codec, with no
well-formedness assumption on either member of the pair. -/
theorem publicFrameToSentinelNumericRAM_spec
    (B : ℕ) (source answer : List Bool)
    (hB : 2 < B)
    (hBinaryB :
      2 ^ (Nat.size source.length + 1) < B)
    (hInputB :
      (bitWords
        (offsetHZAnswerPairBits
          (source, answer))).length < B) :
    Spec B
      (fun σ =>
        σ.inp =
          (bitWords
            (offsetHZAnswerPairBits
              (source, answer))).length ::
            bitWords
              (offsetHZAnswerPairBits
                (source, answer)) ∧
        σ.InpBounded B)
      publicFrameToSentinelNumericRAM
      (fun σ τ =>
        τ.out = σ.out ++
          (bitWords source ++
            2 :: bitWords answer) ∧
        τ.inp = [])
      (3 +
        (((100 * (Nat.size source.length + 1) + 14) +
          (44 * Nat.size source.length + 22)) +
          (11 * (source.length + answer.length) + 22))) := by
  let header := FairDivision.FE.lengthPrefixedNatBits
    source.length
  let tail := bitWords source ++ bitWords answer
  let x := bitWords
    (offsetHZAnswerPairBits
      (source, answer))
  have hsplit : x = bitWords header ++ tail := by
    simp [x, header, tail,
      offsetHZAnswerPairBits,
      pureFanoutAnswerPairBits,
      bitWords, List.map_append,
      List.append_assoc]
  have hheaderB :
      (bitWords header ++ tail).length < B := by
    rw [← hsplit]
    simpa [x] using hInputB
  have htailB : tail.length < B := by
    have hx : x.length < B := by
      simpa [x] using hInputB
    rw [hsplit] at hx
    simp only [List.length_append] at hx
    omega
  have hsourceB : source.length < B := by
    simp [tail, bitWords] at htailB
    omega
  have hanswerB : answer.length < B := by
    simp [tail, bitWords] at htailB
    omega
  have htotalB :
      source.length + answer.length < B := by
    simpa [tail, bitWords] using htailB
  intro σ ⟨hin, hbounded⟩
  have hOne : 1 < B := by omega
  obtain ⟨υ, hrStart, hinυ,
    hremainingυ, hvalidυ,
    hboundedυ, _⟩ :=
    (startInput_spec B x hOne)
      σ ⟨by simpa [x] using hin,
        hbounded⟩
  have hheaderIn :
      υ.inp = bitWords header ++ tail := by
    rw [hinυ, hsplit]
  have hheaderRemaining :
      υ.vars "input.remaining" =
        (bitWords header ++ tail).length := by
    rw [hremainingυ, hsplit]
  obtain ⟨θ, hrHeader, hdecodedθ,
    hinθ, hremainingθ, _, _,
    houtθ⟩ :=
    (readSafeNatHeader_canonical
      B source.length tail hBinaryB
      (by simpa [header] using hheaderB))
      υ ⟨hheaderIn, hheaderRemaining,
        hvalidυ, hboundedυ⟩
  have htailθ : θ.inp =
      bitWords source ++ bitWords answer := by
    simpa [tail] using hinθ
  have hremainingθ' :
      θ.vars "input.remaining" =
        source.length + answer.length := by
    simpa [tail, bitWords] using
      hremainingθ
  obtain ⟨τ, hrPack, houtτ,
    hinτ⟩ :=
    (packSplitSourceSentinel_spec B
      source answer hB hsourceB
      hanswerB htotalB)
      θ ⟨hdecodedθ,
        hremainingθ', htailθ⟩
  refine ⟨τ, ?_, ?_, hinτ⟩
  · simpa [publicFrameToSentinelNumericRAM]
      using hrStart.seq
        (hrHeader.seq hrPack)
  · rw [houtτ, houtθ,
      hrStart.out_eq (by decide)]

end HZPublicFrameSentinelNumericRAM
end FairDivision.FE.Hardness
