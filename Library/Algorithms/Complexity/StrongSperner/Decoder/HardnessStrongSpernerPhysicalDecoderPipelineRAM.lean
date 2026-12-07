import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerThresholdDecoderBounds
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperNumericSetupRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalArrayCapacities
import Mathlib.Tactic

/-!
# Physical numeric setup followed by the exact unary decoder banks

A parsed StrongSperner source leaves the required array capacities
unchanged while filling its original raw table. The fixed numeric setup computes copy and
decoder counts; the fixed decoder producer then fills both the short
threshold bank and full coordinate decoder bank.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalDecoderPipelineRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerNumericBounds
open StrongSpernerPaperNumericSetupRAM
open StrongSpernerThresholdSeparateBankRAM
open StrongSpernerThresholdDecoderScalarHandoffRAM
open StrongSpernerThresholdDecoderBounds
open StrongSpernerPhysicalArrayCapacities
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerDecoderOutputMapNumeric
open StrongSpernerUnaryOutputRowRAM
open MarketTagArrayPrefix

/-- The public decoder path is one fixed, data-independent RAM
command; its loops use the dimensions computed from the source word. -/
def setupAndProduceUnaryDecoder : Com :=
  .seq setupPaperNumericCounts
    produceUnaryDecoderPhysical

/-- Exact physical decoder from a parser state whose array banks
are still the zero-filled capacities of the source instance. -/
theorem setupAndProduceUnaryDecoder_run
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (σ : Env)
    (hB : 7 < B)
    (hK : paperCopyCount N M < B)
    (hDecoderBudget : 6 * (M + 1) ^ 2 < B)
    (hPhysicalDecoderBudget :
      decoderPhysicalWordBudget N M < B)
    (hNσ : σ.vars "source.N" = N)
    (hMσ : σ.vars "source.M" = M)
    (hGσ : σ.vars "source.gates" = gates)
    (hThresholdLengths :
      (σ.arrs "threshold.kind").length =
        unaryDecoderThresholdGates M ∧
      (σ.arrs "threshold.arg0").length =
        unaryDecoderThresholdGates M ∧
      (σ.arrs "threshold.arg1").length =
        unaryDecoderThresholdGates M)
    (hDecoderLengths :
      (σ.arrs "decoder.kind").length =
        unaryDecoderGates M ∧
      (σ.arrs "decoder.arg0").length =
        unaryDecoderGates M ∧
      (σ.arrs "decoder.arg1").length =
        unaryDecoderGates M)
    (hMapLengthσ :
      (σ.arrs "unary.decoderOutput").length =
        N * Nat.size M) :
    ∃ τ, Run B setupAndProduceUnaryDecoder σ τ
      ((26 + (12 * Nat.size M + 12 + 36)) +
        physicalDecoderCost N M) ∧
      ThresholdBoolGateArrays
        (unaryThresholdCircuit M) τ ∧
      DecoderBoolGateArrays
        (unaryDecoderCircuit M hM) τ ∧
      τ.arrs "unary.decoderOutput" =
        decoderOutputWords N M ∧
      τ.vars "source.N" = N ∧
      τ.vars "source.M" = M ∧
      τ.vars "source.gates" = gates ∧
      τ.vars "unary.decoderGateCount" =
        unaryDecoderGates M ∧
      τ.vars "unary.exactBase" =
        unaryDecoderThresholdGates M ∧
      τ.vars "label.gate.count" =
        unaryDecoderGates M ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨hNB, hMB, hNM,
    hThreeNM, hStride⟩ :=
    paperCount_all_bounds B N M hN hM
      (by omega) hK
  obtain ⟨_, hOne, hSquare,
    hTwiceSquare, hThreshold,
    hExact, hBitCount, hBitBlock,
    hThresholdExact, hDecoder⟩ :=
    decoderCount_all_bounds B M
      (by omega) hDecoderBudget
  obtain ⟨υ, rNumeric,
    hNυ, hMυ, hGυ, _, _, _, _, _,
    _, _, _, hBitLimitυ, hBitCountυ,
    hExactBaseυ, hDecoderυ, hLabelCountυ⟩ :=
    setupPaperNumericCounts_run
      B N M gates σ (by omega)
      hN hM hNB hMB hNM
      hThreeNM hStride hK
      hOne hSquare hTwiceSquare
      hThreshold hExact hBitCount
      hBitBlock hThresholdExact hDecoder
      hNσ hMσ hGσ
  let T := unaryThresholdCircuit M
  let Q := unaryDecoderCircuit M hM
  have hThresholdEmpty :
      ThresholdBoolGatePrefixes T 0 υ := by
    apply (thresholdBoolGatePrefixes_iff T 0 υ).2
    rcases hThresholdLengths with ⟨hk, ha0, ha1⟩
    refine ⟨PrefixFilled.zero _ _ ?_,
      PrefixFilled.zero _ _ ?_,
      PrefixFilled.zero _ _ ?_⟩
    · rw [rNumeric.frame_arr "threshold.kind"
        (by decide)]
      simpa only [StrongSpernerGenericBoolGateStoreRAM.genericKindWords,
        List.length_ofFn, unaryDecoderThresholdGates]
        using hk
    · rw [rNumeric.frame_arr "threshold.arg0"
        (by decide)]
      simpa only [StrongSpernerGenericBoolGateStoreRAM.genericFirstOperandWords,
        List.length_ofFn, unaryDecoderThresholdGates]
        using ha0
    · rw [rNumeric.frame_arr "threshold.arg1"
        (by decide)]
      simpa only [StrongSpernerGenericBoolGateStoreRAM.genericSecondOperandWords,
        List.length_ofFn, unaryDecoderThresholdGates]
        using ha1
  have hDecoderEmpty :
      DecoderBoolGatePrefixes Q 0 υ := by
    rcases hDecoderLengths with ⟨hk, ha0, ha1⟩
    refine ⟨PrefixFilled.zero _ _ ?_,
      PrefixFilled.zero _ _ ?_,
      PrefixFilled.zero _ _ ?_⟩
    · rw [rNumeric.frame_arr "decoder.kind"
        (by decide)]
      simpa [StrongSpernerGenericBoolGateStoreRAM.genericKindWords]
        using hk
    · rw [rNumeric.frame_arr "decoder.arg0"
        (by decide)]
      simpa [StrongSpernerGenericBoolGateStoreRAM.genericFirstOperandWords]
        using ha0
    · rw [rNumeric.frame_arr "decoder.arg1"
        (by decide)]
      simpa [StrongSpernerGenericBoolGateStoreRAM.genericSecondOperandWords]
        using ha1
  have hMapLength :
      (υ.arrs "unary.decoderOutput").length =
        N * Nat.size M := by
    rw [rNumeric.frame_arr
      "unary.decoderOutput" (by decide)]
    exact hMapLengthσ
  obtain ⟨τ, rDecoder, hThresholdτ,
    hDecoderτ, hMapτ, hinτ, houtτ⟩ :=
    (produceUnaryDecoderPhysical_spec
      B N M hM
      (decoderTableBounds_of_budget
        N M B hPhysicalDecoderBudget))
      υ ⟨hNυ, hMυ, hBitCountυ,
        hExactBaseυ, hDecoderυ,
        hThresholdEmpty, hDecoderEmpty,
        hMapLength⟩
  have hFrame
      (name : String)
      (hName : name ∉
        produceUnaryDecoderPhysical.wvars) :
      τ.vars name = υ.vars name :=
    rDecoder.frame_var name hName
  exact ⟨τ, rNumeric.seq rDecoder, hThresholdτ, hDecoderτ, hMapτ,
    (hFrame "source.N" (by decide)).trans hNυ,
    (hFrame "source.M" (by decide)).trans hMυ,
    (hFrame "source.gates" (by decide)).trans hGυ,
    (hFrame "unary.decoderGateCount" (by decide)).trans hDecoderυ,
    (hFrame "unary.exactBase" (by decide)).trans hExactBaseυ,
    (hFrame "label.gate.count" (by decide)).trans hLabelCountυ,
    hinτ.trans (rNumeric.frame_inp (by decide)),
    houtτ.trans (rNumeric.out_eq (by decide))⟩

end StrongSpernerPhysicalDecoderPipelineRAM
end FairDivision.FE.Hardness
