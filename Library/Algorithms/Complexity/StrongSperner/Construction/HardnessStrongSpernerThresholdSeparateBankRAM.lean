import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRAMArrayBankRename
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdGateBankRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderAndOutputMapRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalArrayCapacities
import Mathlib.Tactic

/-!
# Separate physical bank for the standalone unary threshold circuit

The threshold circuit and the later corrected label circuit have
different gate counts. Their exact three-column arrays therefore need
distinct fixed capacities. This module transports the existing proved
producer and decoder-copy command from `label.*` to `threshold.*`; the
full decoder remains in `decoder.*`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerThresholdSeparateBankRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open RAMArrayBankRename
open StrongSpernerUnaryThresholdGateBankRAM
open StrongSpernerUnaryDecoderAndOutputMapRAM
open StrongSpernerLabelBoolGateStoreRAM
open StrongSpernerGenericBoolGateMemory
open StrongSpernerGenericBoolGateStoreRAM
open StrongSpernerUnaryThresholdInteriorNumbers
open StrongSpernerUnaryOutputRowRAM
open StrongSpernerDecoderOutputMapNumeric
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerPhysicalArrayCapacities
open MarketTagArrayPrefix

/-- Pairwise swaps leave all scalar names and the separate full
decoder bank untouched. -/
def thresholdBankSwap : String ≃ String :=
  (((Equiv.swap "label.kind" "threshold.kind").trans
    (Equiv.swap "label.arg0" "threshold.arg0")).trans
    (Equiv.swap "label.arg1" "threshold.arg1"))

@[simp] theorem thresholdBankSwap_kind :
    thresholdBankSwap "label.kind" =
      "threshold.kind" := by decide
@[simp] theorem thresholdBankSwap_arg0 :
    thresholdBankSwap "label.arg0" =
      "threshold.arg0" := by decide
@[simp] theorem thresholdBankSwap_arg1 :
    thresholdBankSwap "label.arg1" =
      "threshold.arg1" := by decide

@[simp] theorem thresholdBankSwap_decoder_kind :
    thresholdBankSwap "decoder.kind" =
      "decoder.kind" := by decide
@[simp] theorem thresholdBankSwap_decoder_arg0 :
    thresholdBankSwap "decoder.arg0" =
      "decoder.arg0" := by decide
@[simp] theorem thresholdBankSwap_decoder_arg1 :
    thresholdBankSwap "decoder.arg1" =
      "decoder.arg1" := by decide
@[simp] theorem thresholdBankSwap_outputMap :
    thresholdBankSwap "unary.decoderOutput" =
      "unary.decoderOutput" := by decide

/-- The existing threshold representation, viewed through the
inverse swap, is exactly the physical short threshold bank. -/
def ThresholdBoolGatePrefixes
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (i : ℕ) (σ : Env) : Prop :=
  LabelBoolGatePrefixes Q i
    (renameEnv thresholdBankSwap.symm σ)

def ThresholdBoolGateArrays
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (σ : Env) : Prop :=
  LabelBoolGateArrays Q
    (renameEnv thresholdBankSwap.symm σ)

theorem thresholdBoolGatePrefixes_iff
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (i : ℕ) (σ : Env) :
    ThresholdBoolGatePrefixes Q i σ ↔
      PrefixFilled (genericKindWords Q)
        (σ.arrs "threshold.kind") i ∧
      PrefixFilled (genericFirstOperandWords Q)
        (σ.arrs "threshold.arg0") i ∧
      PrefixFilled (genericSecondOperandWords Q)
        (σ.arrs "threshold.arg1") i := by
  simp [ThresholdBoolGatePrefixes,
    LabelBoolGatePrefixes, renameEnv,
    thresholdBankSwap_kind,
    thresholdBankSwap_arg0,
    thresholdBankSwap_arg1]

theorem thresholdBoolGateArrays_iff
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (σ : Env) :
    ThresholdBoolGateArrays Q σ ↔
      σ.arrs "threshold.kind" =
        genericKindWords Q ∧
      σ.arrs "threshold.arg0" =
        genericFirstOperandWords Q ∧
      σ.arrs "threshold.arg1" =
        genericSecondOperandWords Q := by
  simp [ThresholdBoolGateArrays,
    LabelBoolGateArrays, genericKindWords,
    genericFirstOperandWords,
    genericSecondOperandWords, renameEnv,
    thresholdBankSwap_kind,
    thresholdBankSwap_arg0,
    thresholdBankSwap_arg1]

/-- The full decoder bank is invariant under the short-threshold-bank
swap; thus its produced arrays can be consumed by the unchanged
corrected-label program. -/
theorem decoderBoolGateArrays_rename_iff
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (σ : Env) :
    DecoderBoolGateArrays Q
        (renameEnv thresholdBankSwap.symm σ) ↔
      DecoderBoolGateArrays Q σ := by
  simp [DecoderBoolGateArrays, renameEnv,
    thresholdBankSwap_decoder_kind,
    thresholdBankSwap_decoder_arg0,
    thresholdBankSwap_decoder_arg1]

theorem decoderBoolGatePrefixes_rename_iff
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (i : ℕ) (σ : Env) :
    DecoderBoolGatePrefixes Q i
        (renameEnv thresholdBankSwap.symm σ) ↔
      DecoderBoolGatePrefixes Q i σ := by
  simp [DecoderBoolGatePrefixes, renameEnv,
    thresholdBankSwap_decoder_kind,
    thresholdBankSwap_decoder_arg0,
    thresholdBankSwap_decoder_arg1]

def emitThresholdSeparateBank : Com :=
  renameCom thresholdBankSwap emitUnaryThresholdGateBank

def produceDecoderFromThresholdBank : Com :=
  renameCom thresholdBankSwap produceDecoderAndOutputMap

/-- Exact costed certificate for the existing threshold table producer
in its distinct short physical bank. -/
def emitThresholdSeparateBank_certificate
    (M B : ℕ)
    (hB : 7 < B)
    (hM : M < B)
    (hcount : M + 1 < B)
    (hstride : 2 * (M + 1) < B)
    (hgateB : unaryDecoderThresholdGates M < B)
    (hrowBounds : ∀ k : Fin (M + 1),
      (2 * (M + 1)) * k.val < B ∧
      thresholdCurrentRowBase M k.val < B ∧
      (2 * (M + 1)) * (k.val - 1) < B ∧
      thresholdPreviousRowBase M k.val < B)
    (hcellBounds : ∀ (k r : Fin (M + 1)),
      2 * r.val < B ∧
      thresholdPreviousRowBase M k.val +
        2 * r.val < B ∧
      thresholdPreviousRowBase M k.val +
        2 * r.val - 1 < B ∧
      thresholdPreviousRowBase M k.val +
        2 * r.val + 1 < B ∧
      thresholdCurrentRowBase M k.val +
        2 * r.val < B) :=
  rename_spec thresholdBankSwap
    (emitUnaryThresholdGateBank_spec
      M B hB hM hcount hstride
      hgateB hrowBounds hcellBounds)

/-- The complete decoder-and-output-map certificate transported to
its threshold source bank. The original mathematical proof and exact
cost are retained by `rename_spec`. -/
theorem decoder_source_bank_transport
    {B cost : ℕ}
    {P : Env → Prop}
    {Q : Env → Env → Prop}
    (h : Spec B P produceDecoderAndOutputMap
      Q cost) :
    Spec B
      (fun σ => P
        (renameEnv thresholdBankSwap.symm σ))
      produceDecoderFromThresholdBank
      (fun σ τ => Q
        (renameEnv thresholdBankSwap.symm σ)
        (renameEnv thresholdBankSwap.symm τ))
      cost := by
  simpa [produceDecoderFromThresholdBank]
    using rename_spec thresholdBankSwap h

/-- Zero-filled physical threshold columns have exactly the short
threshold-circuit capacity, giving the transported producer its empty
prefix without preloaded gate data. -/
theorem initial_threshold_bank_prefix
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    ThresholdBoolGatePrefixes
      (unaryThresholdCircuit M) 0
      (initEnv (physicalArrayCapacity C q) bits) := by
  obtain ⟨hk, ha0, ha1⟩ :=
    initial_threshold_bank_lengths C q bits
  apply (thresholdBoolGatePrefixes_iff
    (unaryThresholdCircuit M) 0 _).2
  refine ⟨PrefixFilled.zero _ _ ?_,
    PrefixFilled.zero _ _ ?_,
    PrefixFilled.zero _ _ ?_⟩
  · rw [hk]
    simp [genericKindWords, unaryDecoderThresholdGates] <;> ring
  · rw [ha0]
    simp [genericFirstOperandWords, unaryDecoderThresholdGates] <;> ring
  · rw [ha1]
    simp [genericSecondOperandWords, unaryDecoderThresholdGates] <;> ring

/-- Concrete full decoder and binary-output-map certificate with the
short threshold source bank. This is the exact old physical decoder
proof transported across the three array-name swaps. -/
def produceDecoderFromThresholdBank_certificate
    (N M B : ℕ) (hM : 2 ≤ M)
    (hB : 7 < B)
    (hInputB : M < B)
    (hCountLimitB : M + 1 < B)
    (hBitLimitB : Nat.size M < B)
    (hThresholdB : unaryDecoderThresholdGates M < B)
    (hLastRowBaseB :
      M + 2 * ((M + 1) * M) < B)
    (hOutputBaseB : outputBase M < B)
    (hDecoderB : unaryDecoderGates M < B)
    (hExactBounds : ∀ count : Fin (M + 1),
      2 * count.val < B ∧
      M + 2 * ((M + 1) * M) +
        2 * count.val < B ∧
      M + 2 * ((M + 1) * M) +
        2 * count.val + 3 < B ∧
      unaryDecoderThresholdGates M +
        2 * count.val < B)
    (hOutputBounds : ∀
      (bit : Fin (Nat.size M))
      (count : Fin (M + 1)),
      2 * count.val < B ∧
      unaryDecoderThresholdGates M +
        2 * count.val < B ∧
      unaryDecoderThresholdGates M +
        2 * count.val + 1 < B ∧
      (M + 1) * bit.val < B ∧
      outputBase M +
        (M + 1) * bit.val < B ∧
      outputBase M +
        (M + 1) * bit.val +
        (count.val - 1) < B)
    (hNB : N < B)
    (hNBitsB : N * Nat.size M < B)
    (hMapOutputBaseB :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hStrideB : M + 1 < B)
    (hCoordBounds : ∀ coordinate : Fin N,
      Nat.size M * coordinate.val < B ∧
      unaryDecoderGates M * coordinate.val < B ∧
      unaryDecoderGates M * coordinate.val +
        unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hCellBounds : ∀
      (coordinate : Fin N)
      (bit : Fin (Nat.size M)),
      (M + 1) * bit.val < B ∧
      unaryDecoderGates M * coordinate.val +
        unaryDecoderThresholdGates M +
        unaryDecoderExactGates M +
        (M + 1) * bit.val < B ∧
      decoderOutputAddress M coordinate.val
        bit.val < B) :=
  decoder_source_bank_transport
    (produceDecoderAndOutputMap_spec
      N M B hM hB hInputB
      hCountLimitB hBitLimitB
      hThresholdB hLastRowBaseB
      hOutputBaseB hDecoderB
      hExactBounds hOutputBounds
      hNB hNBitsB hMapOutputBaseB
      hStrideB hCoordBounds hCellBounds)

/-- The exact long decoder arrays and output map begin empty in the
physical source environment, independently of the short bank. -/
theorem initial_decoder_prefix_and_map
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ) (bits : List ℕ) :
    DecoderBoolGatePrefixes
        (unaryDecoderCircuit M hM) 0
        (initEnv (physicalArrayCapacity C q) bits) ∧
      ((initEnv (physicalArrayCapacity C q) bits).arrs
        "unary.decoderOutput").length =
          N * Nat.size M := by
  obtain ⟨hk, ha0, ha1, hmap⟩ :=
    initial_decoder_bank_lengths C q bits
  refine ⟨⟨PrefixFilled.zero _ _ ?_,
    PrefixFilled.zero _ _ ?_,
    PrefixFilled.zero _ _ ?_⟩, hmap⟩
  · rw [hk]
    simp [genericKindWords, unaryDecoderThresholdGates] <;> ring
  · rw [ha0]
    simp [genericFirstOperandWords, unaryDecoderThresholdGates] <;> ring
  · rw [ha1]
    simp [genericSecondOperandWords, unaryDecoderThresholdGates] <;> ring

end StrongSpernerThresholdSeparateBankRAM
end FairDivision.FE.Hardness
