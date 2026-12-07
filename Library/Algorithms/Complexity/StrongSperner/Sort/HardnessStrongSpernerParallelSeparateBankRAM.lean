import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRAMArrayBankRename
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedParallelBlockRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockPipelineRAM
import Mathlib.Tactic

/-!
# Separate physical bank for the parallel corrected Boolean circuit

The source parser's `raw.*` arrays contain the original gate table and
have length `gates`. The parallel circuit has a larger gate table. A
bijective name swap transports the already proved fixed copier and
Boolean-block descriptor producer to `parallel.*` destination arrays.
It changes no instruction count and leaves the original source arrays
available through the corrected-label construction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerParallelSeparateBankRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open RAMArrayBankRename
open StrongSpernerCorrectedParallelBlockRAM
open StrongSpernerGenericBoolBlockPipelineRAM
open StrongSpernerGenericBoolGateMemory
open StrongSpernerGateDescriptorRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerRawGateArraysRAM
open StrongSpernerBoolResultSlotRAM
open StrongSpernerBoolBlockSlotsRAM

/-- Three disjoint array-name swaps, applied to one fixed command. -/
def parallelBankSwap : String ≃ String :=
  ((Equiv.swap "raw.kind" "parallel.kind").trans
    (Equiv.swap "raw.arg0" "parallel.arg0")).trans
    (Equiv.swap "raw.arg1" "parallel.arg1")

@[simp] theorem parallelBankSwap_kind :
    parallelBankSwap "raw.kind" = "parallel.kind" := by
  decide

@[simp] theorem parallelBankSwap_arg0 :
    parallelBankSwap "raw.arg0" = "parallel.arg0" := by
  decide

@[simp] theorem parallelBankSwap_arg1 :
    parallelBankSwap "raw.arg1" = "parallel.arg1" := by
  decide

@[simp] theorem parallelBankSwap_sourceField
    (f : StrongSpernerDescriptorCellStoreRAM.DescriptorField) :
    parallelBankSwap f.arrayName = f.arrayName := by
  cases f <;> decide

@[simp] theorem parallelBankSwap_blockInput :
    parallelBankSwap "block.inputWire" =
      "block.inputWire" := by decide

@[simp] theorem parallelBankSwap_blockPrevious :
    parallelBankSwap "block.previousWire" =
      "block.previousWire" := by decide

/-- Full source descriptor prefixes are unchanged by the parallel
bank rename. -/
theorem descriptorPrefixes_rename_iff
    {n G : ℕ} (D : PureCircuit n G)
    (k : ℕ) (σ : Env) :
    DescriptorPrefixes D k
      (renameEnv parallelBankSwap.symm σ) ↔
        DescriptorPrefixes D k σ := by
  simp [DescriptorPrefixes, renameEnv,
    parallelBankSwap_sourceField]

/-- Exact full source descriptor arrays are similarly unchanged. -/
theorem gateDescriptorArrays_rename_iff
    {n G : ℕ} (D : PureCircuit n G)
    (σ : Env) :
    GateDescriptorArrays D
      (renameEnv parallelBankSwap.symm σ) ↔
        GateDescriptorArrays D σ := by
  have h0 := parallelBankSwap_sourceField .tag0
  have h1 := parallelBankSwap_sourceField .tag1
  have ha := parallelBankSwap_sourceField .arity
  have hf := parallelBankSwap_sourceField .first
  have hs := parallelBankSwap_sourceField .second
  have ht := parallelBankSwap_sourceField .third
  simp only [DescriptorField.arrayName] at h0 h1 ha hf hs ht
  simp [GateDescriptorArrays, renameEnv, h0, h1, ha, hf, hs, ht]

/-- The old generic gate-array predicate, viewed through the inverse
bank rename, is exactly the new physical parallel bank. -/
def ParallelBoolGateArrays
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (σ : Env) : Prop :=
  GenericBoolGateArrays Q
    (renameEnv parallelBankSwap.symm σ)

/-- The transported generic predicate states exact values of the
three concrete `parallel.*` arrays. -/
theorem parallelBoolGateArrays_iff
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (σ : Env) :
    ParallelBoolGateArrays Q σ ↔
      σ.arrs "parallel.kind" =
        List.ofFn (fun i : Fin gates =>
          boolKind (Q.gate i)) ∧
      σ.arrs "parallel.arg0" =
        List.ofFn (fun i : Fin gates =>
          boolFirstOperand (Q.gate i)) ∧
      σ.arrs "parallel.arg1" =
        List.ofFn (fun i : Fin gates =>
          boolSecondOperand (Q.gate i)) := by
  simp [ParallelBoolGateArrays,
    GenericBoolGateArrays, renameEnv,
    parallelBankSwap_kind,
    parallelBankSwap_arg0,
    parallelBankSwap_arg1]

/-- Copy the corrected unary label circuit into physically separate
parallel arrays, retaining the copied command's exact cost. -/
def copyCorrectedParallelSeparate : Com :=
  renameCom parallelBankSwap
    StrongSpernerParallelGateTableRAM.copyParallelGateTable

/-- Build the Pure-Circuit descriptors from the separate bank. -/
def produceParallelBoolBlockSeparate : Com :=
  renameCom parallelBankSwap
    produceGenericBoolBlockDescriptors

/-- A direct transport of the concrete corrected parallel copy
specification. Its precondition mentions `parallel.*` through the
inverse view; it imposes no extra algorithmic hypothesis. -/
theorem copyCorrectedParallelSeparate_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (hB : 9 < B)
    (hK : q + 1 < B)
    (hinputs : N * M < B)
    (hgates : C.correctedUnaryGates < B)
    (hKinputs : (q + 1) * (N * M) < B)
    (hKgates :
      (q + 1) * C.correctedUnaryGates < B)
    (hshift : ∀ copy : Fin (q + 1),
      ∀ i : Fin C.correctedUnaryGates,
      (N * M) * copy.val < B ∧
      C.correctedUnaryGates * copy.val < B ∧
      boolFirstOperand
          ((C.unaryCorrectedLabelCircuit hM).gate i) +
        (N * M) * copy.val < B ∧
      boolFirstOperand
          ((C.unaryCorrectedLabelCircuit hM).gate i) +
        C.correctedUnaryGates * copy.val < B ∧
      boolSecondOperand
          ((C.unaryCorrectedLabelCircuit hM).gate i) +
        C.correctedUnaryGates * copy.val < B) :
    let Q := C.unaryCorrectedLabelCircuit hM
    let P := correctedParallelLabelCircuit C hM q
    Spec B
      (fun σ =>
        StrongSpernerLabelBoolGateLoadRAM.LabelBoolGateArrays
          Q (renameEnv parallelBankSwap.symm σ) ∧
        (renameEnv parallelBankSwap.symm σ).vars
          "parallel.copy.count" = q + 1 ∧
        (renameEnv parallelBankSwap.symm σ).vars
          "label.input.count" = N * M ∧
        (renameEnv parallelBankSwap.symm σ).vars
          "label.gate.count" =
            C.correctedUnaryGates ∧
        ((renameEnv parallelBankSwap.symm σ).arrs
          "raw.kind").length =
            (q + 1) * C.correctedUnaryGates ∧
        ((renameEnv parallelBankSwap.symm σ).arrs
          "raw.arg0").length =
            (q + 1) * C.correctedUnaryGates ∧
        ((renameEnv parallelBankSwap.symm σ).arrs
          "raw.arg1").length =
            (q + 1) * C.correctedUnaryGates)
      copyCorrectedParallelSeparate
      (fun σ τ =>
        ParallelBoolGateArrays P τ ∧
        StrongSpernerLabelBoolGateLoadRAM.LabelBoolGateArrays
          Q (renameEnv parallelBankSwap.symm τ) ∧
        (renameEnv parallelBankSwap.symm τ).vars
          "parallel.copy" = q + 1 ∧
        (renameEnv parallelBankSwap.symm τ).inp =
          (renameEnv parallelBankSwap.symm σ).inp ∧
        (renameEnv parallelBankSwap.symm τ).out =
          (renameEnv parallelBankSwap.symm σ).out)
      (((58 * C.correctedUnaryGates + 10) + 4)
        * (q + 1) + 6) := by
  dsimp [copyCorrectedParallelSeparate,
    ParallelBoolGateArrays]
  exact rename_spec parallelBankSwap
    (correctedParallel_gateTable_spec C hM q
      hB hK hinputs hgates hKinputs
      hKgates hshift)

/-- The same name transport applies to the complete nine-descriptor
Boolean-block writer. Its arithmetic and execution cost are exactly
the generic theorem's, and its gate source is now `parallel.*`. -/
theorem produceParallelBoolBlockSeparate_spec
    {inputs outputs gates baseWires baseGates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (base : PureCircuit baseWires baseGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (hB : 9 < B)
    (hinputs : inputs < B)
    (hgates : gates < B)
    (hwhole : baseWires + 9 * gates + 8 < B)
    (hwires : baseWires + gates * 9 < B)
    (houtputGates : baseGates + gates * 9 < B) :
    let D := boolBlockRawCircuit base Q input zero one
    Spec B
      (fun σ =>
        ParallelBoolGateArrays Q σ ∧
        (renameEnv parallelBankSwap.symm σ).vars
          "raw.gate.count" = gates ∧
        (renameEnv parallelBankSwap.symm σ).vars
          "block.baseWires" = baseWires ∧
        ((renameEnv parallelBankSwap.symm σ).arrs
          "block.previousWire").length = gates ∧
        (renameEnv parallelBankSwap.symm σ).vars
          "source.gate.i" = baseGates ∧
        DescriptorPrefixes D baseGates
          (renameEnv parallelBankSwap.symm σ) ∧
        (renameEnv parallelBankSwap.symm σ).vars
          "block.zero" =
            (boolBlockWireCode baseWires gates
              (.inl zero)).val ∧
        (renameEnv parallelBankSwap.symm σ).vars
          "block.one" =
            (boolBlockWireCode baseWires gates
              (.inl one)).val ∧
        (renameEnv parallelBankSwap.symm σ).arrs
          "block.inputWire" =
            List.ofFn (fun a : Fin inputs =>
              (boolBlockWireCode baseWires gates
                (.inl (input a))).val) ∧
        (renameEnv parallelBankSwap.symm σ).vars
          "block.slot.count" = 9)
      produceParallelBoolBlockSeparate
      (fun σ τ =>
        GateDescriptorArrays D
          (renameEnv parallelBankSwap.symm τ) ∧
        (renameEnv parallelBankSwap.symm τ).vars
          "source.gate.i" =
            baseGates + gates * 9 ∧
        (renameEnv parallelBankSwap.symm τ).vars
          "raw.gate.i" = gates ∧
        (renameEnv parallelBankSwap.symm τ).inp =
          (renameEnv parallelBankSwap.symm σ).inp ∧
        (renameEnv parallelBankSwap.symm τ).out =
          (renameEnv parallelBankSwap.symm σ).out)
      (((9 + 6 +
          (4 * resultSlotDecision.height + 2) + 7 + 8)
          * gates + 6) +
        ((((boolBlockGateBudget + 12) * 9 + 6)
          + 8) * gates + 6)) := by
  dsimp [produceParallelBoolBlockSeparate,
    ParallelBoolGateArrays]
  exact rename_spec parallelBankSwap
    (produceGenericBoolBlockDescriptors_spec
      Q base input zero one hB hinputs
      hgates hwhole hwires houtputGates)

end StrongSpernerParallelSeparateBankRAM
end FairDivision.FE.Hardness
