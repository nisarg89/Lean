import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerInitialSourceRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedLabelWordBounds
import Mathlib.Tactic

/-!
# Zero-memory public source through the complete corrected label table

This composes the physical public-word parser, the standalone threshold
and unary decoder producers, and the manuscript's copied-decoder,
original-gate, and four-gate boundary correction passes.  The caller
provides numerical word margins; no prepared array values or machine
adapters are premises.

This is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerInitialCorrectedLabelRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerInitialSourceRAM
open StrongSpernerPhysicalArrayCapacities
open StrongSpernerDecoderToCorrectedLabelRAM
open StrongSpernerCorrectedLabelWordBounds
open StrongSpernerThresholdDecoderBounds
open StrongSpernerThresholdDecoderScalarHandoffRAM
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerRawDescriptorFinish
open FairDivision.FE.RAMArrayLengthPreservation

/-- A single fixed command reads the source and constructs its full
corrected unary label table in the distinct `label.*` bank. -/
def initializeReadAndProduceCorrectedLabel : Com :=
  .seq initializeAndReadStrongSpernerSource
    setupDecoderAndCorrectedLabel

def decoderAndCorrectedLabelCost (N M gates : ℕ) : ℕ :=
  ((26 + (12 * Nat.size M + 12 + 36)) +
    physicalDecoderCost N M) +
    (36 +
      ((((58 * unaryDecoderGates M + 10) + 4) * N + 6) + 4 +
        ((58 + 4) * gates + 6) + 4 +
        ((41 + ((47 + 4) * 4 + 6) + 4 + 4) * N + 6)))

/-- Complete public-input-to-corrected-label production.  Every bank
starts zeroed at the fixed physical capacity function. -/
theorem initializeReadAndProduceCorrectedLabel_run
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (hB : 8 < B)
    (hword : (strongSpernerCircuitBits C).length + 2 < B)
    (hK : paperCopyCount N M < B)
    (hDecoderBudget : 6 * (M + 1) ^ 2 < B)
    (hPhysicalDecoder : decoderPhysicalWordBudget N M < B)
    (hCorrected : correctedLabelWordBudget N M gates < B) :
    let q := paperPurifyGates N M
    let input := (strongSpernerCircuitBits C).length ::
      bitWords (strongSpernerCircuitBits C)
    let σ := initEnv (physicalArrayCapacity C q) input
    ∃ τ, Run B initializeReadAndProduceCorrectedLabel σ τ
        (initialSourceReadCost C +
          decoderAndCorrectedLabelCost N M gates) ∧
      LabelBoolGateArrays (C.unaryCorrectedLabelCircuit hM) τ ∧
      RawSourceDescriptorArrays C τ ∧
      τ.vars "source.N" = N ∧
      τ.vars "source.M" = M ∧
      τ.vars "source.gates" = gates ∧
      τ.inp = [] ∧ τ.out = [] ∧
      (∀ a, (τ.arrs a).length = physicalArrayCapacity C q a) := by
  dsimp
  let q := paperPurifyGates N M
  let bits := strongSpernerCircuitBits C
  let input := bits.length :: bitWords bits
  let σ := initEnv (physicalArrayCapacity C q) input
  have hLabelBounds := correctedLabelWordBounds_of_budget C hM hCorrected
  obtain ⟨υ, rParse, hRawυ, hNυ, hMυ, hGυ,
    hinυ, _, _, houtυ, hLengthsυ, _⟩ :=
    initializeAndReadStrongSpernerSource_run C q hB hword
      hLabelBounds.binaryInputs
  have hLength (a : String) :
      (υ.arrs a).length = (σ.arrs a).length := by
    rw [hLengthsυ a]
    simp [σ, initEnv]
  have hThresholdLengths := initial_threshold_bank_lengths C q input
  rw [← hLength "threshold.kind", ← hLength "threshold.arg0",
    ← hLength "threshold.arg1"] at hThresholdLengths
  have hDecoderLengths := initial_decoder_bank_lengths C q input
  rw [← hLength "decoder.kind", ← hLength "decoder.arg0",
    ← hLength "decoder.arg1", ← hLength "unary.decoderOutput"]
    at hDecoderLengths
  have hLabelLengths := initial_corrected_label_lengths_exact C q input
  rw [← hLength "label.kind", ← hLength "label.arg0",
    ← hLength "label.arg1"] at hLabelLengths
  obtain ⟨τ, rLabel, hLabelτ, hRawτ, hinLabel, houtLabel⟩ :=
    setupDecoderAndCorrectedLabel_run C hN hM υ (by omega)
      hK hDecoderBudget hPhysicalDecoder hLabelBounds
      hNυ hMυ hGυ hRawυ hThresholdLengths
      ⟨hDecoderLengths.1, hDecoderLengths.2.1,
        hDecoderLengths.2.2.1⟩
      hDecoderLengths.2.2.2 hLabelLengths
  have rAll : Run B initializeReadAndProduceCorrectedLabel σ τ
      (initialSourceReadCost C +
        decoderAndCorrectedLabelCost N M gates) := by
    simpa [initializeReadAndProduceCorrectedLabel,
      decoderAndCorrectedLabelCost] using rParse.seq rLabel
  refine ⟨τ, rAll, hLabelτ, hRawτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rLabel.frame_var "source.N" (by decide)]
    exact hNυ
  · rw [rLabel.frame_var "source.M" (by decide)]
    exact hMυ
  · rw [rLabel.frame_var "source.gates" (by decide)]
    exact hGυ
  · exact hinLabel.trans hinυ
  · exact houtLabel.trans houtυ
  · intro a
    exact run_initial_array_length (physicalArrayCapacity C q)
      input rAll a

end StrongSpernerInitialCorrectedLabelRAM
end FairDivision.FE.Hardness
