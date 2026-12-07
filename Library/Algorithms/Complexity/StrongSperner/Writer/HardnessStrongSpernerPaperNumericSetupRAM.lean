import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderCountSetupRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperCountsSetupRAM
import Mathlib.Tactic

/-!
# Combined fixed physical numeric setup for the paper source

The parsed unary N and M determine the paper copy count, feedback
stride, M's bit length, and all unary-decoder gate-count scalars. This
command composes three actual RAM programs and preserves the parsed
source fields.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPaperNumericSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerPaperCountsSetupRAM
open StrongSpernerUnaryBitCountSetupRAM
open StrongSpernerDecoderCountSetupRAM

def setupPaperNumericCounts : Com :=
  .seq setupPaperCounts
    (.seq setupUnaryBitCount setupDecoderGateCounts)

theorem setupPaperNumericCounts_run
    (B N M gates : ℕ) (σ : Env)
    (hB : 3 < B)
    (hN : 0 < N) (hM : 2 ≤ M)
    (hNB : N < B) (hMB : M < B)
    (hNM : N * M < B)
    (hThreeNM : 3 * (N * M) < B)
    (hStride : 2 * (N * M) < B)
    (hK : paperCopyCount N M < B)
    (hOne : M + 1 < B)
    (hSquare : (M + 1) * (M + 1) < B)
    (hTwiceSquare :
      2 * ((M + 1) * (M + 1)) < B)
    (hThreshold : unaryDecoderThresholdGates M < B)
    (hExact : unaryDecoderExactGates M < B)
    (hBitCount : Nat.size M < B)
    (hBitBlock : Nat.size M * (M + 1) < B)
    (hThresholdExact :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hDecoder : unaryDecoderGates M < B)
    (hSourceN : σ.vars "source.N" = N)
    (hSourceM : σ.vars "source.M" = M)
    (hSourceG : σ.vars "source.gates" = gates) :
    ∃ τ, Run B setupPaperNumericCounts σ τ
        (26 + (12 * Nat.size M + 12 + 36)) ∧
      τ.vars "source.N" = N ∧
      τ.vars "source.M" = M ∧
      τ.vars "source.gates" = gates ∧
      τ.vars "paper.nm" = N * M ∧
      τ.vars "paper.copyCount" =
        paperCopyCount N M ∧
      τ.vars "paper.q" = paperPurifyGates N M ∧
      τ.vars "sorter.copy.limit" =
        paperCopyCount N M ∧
      τ.vars "sorter.coordinate.limit" = N ∧
      τ.vars "feedback.unary.limit" = M ∧
      τ.vars "feedback.sampleStride" =
        2 * N * M ∧
      τ.vars "feedback.i.limit" = N * M ∧
      τ.vars "unary.bit.limit" = Nat.size M ∧
      τ.vars "unary.bitCount" = Nat.size M ∧
      τ.vars "unary.exactBase" =
        unaryDecoderThresholdGates M ∧
      τ.vars "unary.decoderGateCount" =
        unaryDecoderGates M ∧
      τ.vars "label.gate.count" =
        unaryDecoderGates M := by
  obtain ⟨υ, rCounts, hNMυ, hKυ,
    hqυ, hCopyυ, hUnaryυ, hStrideυ,
    hFeedbackυ, hCoordυ,
    hSourceNυ, hSourceMυ, hSourceGυ⟩ :=
    setupPaperCounts_run B N M gates σ
      hB hN hM hNB hMB hNM
      hThreeNM hStride hK
      hSourceN hSourceM hSourceG
  obtain ⟨θ, rBits, hSourceMθ,
    hLimitθ, hCountθ⟩ :=
    setupUnaryBitCount_run B M υ
      (by omega) hMB hSourceMυ
  obtain ⟨τ, rDecoder, hBaseτ,
    hDecoderτ, hLabelτ,
    hCountτ, hSourceMτ⟩ :=
    setupDecoderGateCounts_run B M θ
      (by omega) hMB hOne hSquare
      hTwiceSquare hThreshold hExact
      hBitCount hBitBlock
      hThresholdExact hDecoder
      hSourceMθ hCountθ
  have rLater : Run B
      (.seq setupUnaryBitCount
        setupDecoderGateCounts)
      υ τ (12 * Nat.size M + 12 + 36) := by
    simpa using rBits.seq rDecoder
  have hFrame
      (name : String)
      (hName :
        name ∉ (Com.seq setupUnaryBitCount
          setupDecoderGateCounts).wvars) :
      τ.vars name = υ.vars name :=
    rLater.frame_var name hName
  have hSourceNτ : τ.vars "source.N" = N := by
    rw [hFrame "source.N" (by decide)]
    exact hSourceNυ
  have hSourceGτ : τ.vars "source.gates" = gates := by
    rw [hFrame "source.gates" (by decide)]
    exact hSourceGυ
  have hNMτ : τ.vars "paper.nm" = N * M := by
    rw [hFrame "paper.nm" (by decide)]
    exact hNMυ
  have hKτ : τ.vars "paper.copyCount" =
      paperCopyCount N M := by
    rw [hFrame "paper.copyCount" (by decide)]
    exact hKυ
  have hqτ : τ.vars "paper.q" =
      paperPurifyGates N M := by
    rw [hFrame "paper.q" (by decide)]
    exact hqυ
  have hCopyτ : τ.vars "sorter.copy.limit" =
      paperCopyCount N M := by
    rw [hFrame "sorter.copy.limit" (by decide)]
    exact hCopyυ
  have hCoordτ : τ.vars "sorter.coordinate.limit" = N := by
    rw [hFrame "sorter.coordinate.limit" (by decide)]
    exact hCoordυ
  have hUnaryτ : τ.vars "feedback.unary.limit" = M := by
    rw [hFrame "feedback.unary.limit" (by decide)]
    exact hUnaryυ
  have hStrideτ : τ.vars "feedback.sampleStride" =
      2 * N * M := by
    rw [hFrame "feedback.sampleStride" (by decide)]
    exact hStrideυ
  have hFeedbackτ : τ.vars "feedback.i.limit" =
      N * M := by
    rw [hFrame "feedback.i.limit" (by decide)]
    exact hFeedbackυ
  have hLimitτ : τ.vars "unary.bit.limit" =
      Nat.size M := by
    rw [rDecoder.frame_var
      "unary.bit.limit" (by decide)]
    exact hLimitθ
  refine ⟨τ, ?_, hSourceNτ, hSourceMτ,
    hSourceGτ, hNMτ, hKτ, hqτ,
    hCopyτ, hCoordτ, hUnaryτ,
    hStrideτ, hFeedbackτ, hLimitτ,
    hCountτ, hBaseτ, hDecoderτ,
    hLabelτ⟩
  simpa [setupPaperNumericCounts]
    using rCounts.seq rLater

end StrongSpernerPaperNumericSetupRAM
end FairDivision.FE.Hardness
