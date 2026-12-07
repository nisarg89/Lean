import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseDescriptorCopyTableRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelSeparateBankRAM
import Mathlib.Tactic

/-!
# Physical base prefix followed by the corrected parallel Boolean block

The short free/PURIFY bank is copied into the full final bank. The
nine-gate Boolean-block writer then reads the separately named
parallel Boolean bank and fills the remaining final descriptors. Both
array capacities and their exact costs are retained.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBaseToParallelBlockRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBaseDescriptorCopyTableRAM
open StrongSpernerBaseSeparateBankRAM
open StrongSpernerParallelSeparateBankRAM
open RAMArrayBankRename
open StrongSpernerGateDescriptorRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerBoolResultSlotRAM
open StrongSpernerBoolBlockSlotsRAM

/-- Copy the old gates into the final arrays and emit all nine
Pure-Circuit descriptors for each parallel Boolean gate. -/
def produceBaseAndParallelBlock : Com :=
  .seq copyAllBaseDescriptors
    produceParallelBoolBlockSeparate

/-- Exact preliminary circuit descriptors from two disjoint source
banks, with the prefix-copy cost visible in the final bound. -/
theorem produceBaseAndParallelBlock_spec
    {inputs outputs boolGates baseWires baseGates B : ℕ}
    (base : PureCircuit baseWires baseGates)
    (Q : FairDivision.FE.BoolCircuit
      inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (hB : 9 < B)
    (hBaseGatesB : baseGates < B)
    (hinputs : inputs < B)
    (hgates : boolGates < B)
    (hwhole : baseWires + 9 * boolGates + 8 < B)
    (hwires : baseWires + boolGates * 9 < B)
    (houtputGates :
      baseGates + boolGates * 9 < B) :
    let D := boolBlockRawCircuit
      base Q input zero one
    Spec B
      (fun σ =>
        BaseDescriptorArrays base σ ∧
        ParallelBoolGateArrays Q σ ∧
        σ.vars "base.gate.count" = baseGates ∧
        DescriptorPrefixes D 0 σ ∧
        σ.vars "raw.gate.count" = boolGates ∧
        σ.vars "block.baseWires" = baseWires ∧
        (σ.arrs "block.previousWire").length =
          boolGates ∧
        σ.vars "block.zero" =
          (boolBlockWireCode baseWires boolGates
            (.inl zero)).val ∧
        σ.vars "block.one" =
          (boolBlockWireCode baseWires boolGates
            (.inl one)).val ∧
        σ.arrs "block.inputWire" =
          List.ofFn (fun a : Fin inputs =>
            (boolBlockWireCode baseWires boolGates
              (.inl (input a))).val) ∧
        σ.vars "block.slot.count" = 9)
      produceBaseAndParallelBlock
      (fun σ τ =>
        GateDescriptorArrays D τ ∧
        τ.vars "source.gate.i" =
          baseGates + boolGates * 9 ∧
        τ.vars "raw.gate.i" = boolGates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((32 * baseGates + 6) +
        (((9 + 6 +
          (4 * resultSlotDecision.height + 2) +
          7 + 8) * boolGates + 6) +
        ((((boolBlockGateBudget + 12) * 9 + 6) +
          8) * boolGates + 6))) := by
  dsimp
  intro σ ⟨hBaseσ, hParallelσ,
    hBaseCountσ, hPrefixσ,
    hRawCountσ, hBaseWiresσ,
    hPreviousLengthσ,
    hZeroσ, hOneσ,
    hInputσ, hSlotσ⟩
  let D := boolBlockRawCircuit
    base Q input zero one
  obtain ⟨υ, rBase,
    hBaseCursorυ, _, hPrefixυ,
    hinυ, houtυ⟩ :=
    (copyAllBaseDescriptors_spec
      base Q input zero one
      (by omega : 3 < B)
      hBaseGatesB hwires)
      σ ⟨hBaseCountσ, hBaseσ,
        hPrefixσ⟩
  have hParallelυ :
      ParallelBoolGateArrays Q υ := by
    obtain ⟨hk, hu, hv⟩ :=
      (parallelBoolGateArrays_iff Q σ).mp
        hParallelσ
    apply (parallelBoolGateArrays_iff Q υ).mpr
    refine ⟨?_, ?_, ?_⟩
    · rw [rBase.frame_arr "parallel.kind"
        (by decide)]
      exact hk
    · rw [rBase.frame_arr "parallel.arg0"
        (by decide)]
      exact hu
    · rw [rBase.frame_arr "parallel.arg1"
        (by decide)]
      exact hv
  have hRawCountυ : υ.vars "raw.gate.count" =
      boolGates := by
    rw [rBase.frame_var "raw.gate.count"
      (by decide)]
    exact hRawCountσ
  have hBaseWiresυ :
      υ.vars "block.baseWires" =
        baseWires := by
    rw [rBase.frame_var "block.baseWires"
      (by decide)]
    exact hBaseWiresσ
  have hPreviousLengthυ :
      (υ.arrs "block.previousWire").length =
        boolGates := by
    rw [rBase.frame_arr "block.previousWire"
      (by decide)]
    exact hPreviousLengthσ
  have hZeroυ : υ.vars "block.zero" =
      (boolBlockWireCode baseWires boolGates
        (.inl zero)).val := by
    rw [rBase.frame_var "block.zero"
      (by decide)]
    exact hZeroσ
  have hOneυ : υ.vars "block.one" =
      (boolBlockWireCode baseWires boolGates
        (.inl one)).val := by
    rw [rBase.frame_var "block.one"
      (by decide)]
    exact hOneσ
  have hInputυ : υ.arrs "block.inputWire" =
      List.ofFn (fun a : Fin inputs =>
        (boolBlockWireCode baseWires boolGates
          (.inl (input a))).val) := by
    rw [rBase.frame_arr "block.inputWire"
      (by decide)]
    exact hInputσ
  have hSlotυ : υ.vars "block.slot.count" =
      9 := by
    rw [rBase.frame_var "block.slot.count"
      (by decide)]
    exact hSlotσ
  have hBlockPre :
      ParallelBoolGateArrays Q υ ∧
      (renameEnv parallelBankSwap.symm υ).vars
        "raw.gate.count" = boolGates ∧
      (renameEnv parallelBankSwap.symm υ).vars
        "block.baseWires" = baseWires ∧
      ((renameEnv parallelBankSwap.symm υ).arrs
        "block.previousWire").length =
          boolGates ∧
      (renameEnv parallelBankSwap.symm υ).vars
        "source.gate.i" = baseGates ∧
      DescriptorPrefixes D baseGates
        (renameEnv parallelBankSwap.symm υ) ∧
      (renameEnv parallelBankSwap.symm υ).vars
        "block.zero" =
          (boolBlockWireCode baseWires boolGates
            (.inl zero)).val ∧
      (renameEnv parallelBankSwap.symm υ).vars
        "block.one" =
          (boolBlockWireCode baseWires boolGates
            (.inl one)).val ∧
      (renameEnv parallelBankSwap.symm υ).arrs
        "block.inputWire" =
          List.ofFn (fun a : Fin inputs =>
            (boolBlockWireCode baseWires boolGates
              (.inl (input a))).val) ∧
      (renameEnv parallelBankSwap.symm υ).vars
        "block.slot.count" = 9 := by
    refine ⟨hParallelυ,
      hRawCountυ, hBaseWiresυ,
      ?_, hBaseCursorυ, ?_,
      hZeroυ, hOneυ, ?_,
      hSlotυ⟩
    · simpa [renameEnv,
        parallelBankSwap_blockPrevious]
        using hPreviousLengthυ
    · exact (descriptorPrefixes_rename_iff
        D baseGates υ).mpr hPrefixυ
    · simpa [renameEnv,
        parallelBankSwap_blockInput]
        using hInputυ
  obtain ⟨τ, rBlock, hArraysτ,
    hCursorτ, hRawCursorτ,
    hinτ, houtτ⟩ :=
    (produceParallelBoolBlockSeparate_spec
      Q base input zero one hB
      hinputs hgates hwhole
      hwires houtputGates)
      υ hBlockPre
  exact ⟨τ,
    by simpa [produceBaseAndParallelBlock]
      using rBase.seq rBlock,
    (gateDescriptorArrays_rename_iff D τ).mp
      hArraysτ,
    hCursorτ, hRawCursorτ,
    hinτ.trans hinυ,
    houtτ.trans houtυ⟩

end StrongSpernerBaseToParallelBlockRAM
end FairDivision.FE.Hardness
