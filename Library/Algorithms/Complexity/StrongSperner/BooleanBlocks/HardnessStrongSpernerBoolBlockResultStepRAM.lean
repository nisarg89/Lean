import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockResultAddressRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateLoadRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockBaseRAM
import Mathlib.Tactic

/-!
# Physical previous-result address step for one parsed source gate

This fixed command reloads one raw Boolean record, computes its nine
wire block base, selects its result slot, and fills one cell in the
previous-result address array.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockResultStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerRawDescriptorFinish
open StrongSpernerRawGateLoadRAM
open StrongSpernerBoolBlockBaseRAM
open StrongSpernerBoolBlockNumericAddresses
open StrongSpernerBoolResultSlotRAM
open StrongSpernerBoolBlockResultAddressRAM
open MarketTagArrayPrefix

def producePreviousWireCell : Com :=
  .seq loadRawBooleanGate
    (.seq prepareBoolBlockBase
      (.seq prepareResultSlot storeResultAddress))

theorem producePreviousWireCell_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (baseWires : ℕ) (i : Fin gates)
    (hB : 9 < B)
    (hinputs : N * Nat.size M < B)
    (hgates : gates < B)
    (hwhole : baseWires + 9 * i.val + 8 < B) :
    Spec B
      (fun σ =>
        RawSourceDescriptorArrays C σ ∧
        σ.vars "raw.gate.i" = i.val ∧
        σ.vars "block.baseWires" = baseWires ∧
        PrefixFilled (previousWireWords C baseWires)
          (σ.arrs "block.previousWire") i.val)
      producePreviousWireCell
      (fun σ τ =>
        RawSourceDescriptorArrays C τ ∧
        τ.vars "raw.gate.i" = i.val ∧
        PrefixFilled (previousWireWords C baseWires)
          (τ.arrs "block.previousWire")
            (i.val + 1) ∧
        τ.vars "block.baseWires" = baseWires ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (9 + 6 +
        (4 * resultSlotDecision.height + 2) + 7) := by
  intro σ ⟨hrawσ, hcursorσ,
    hbaseσ, hprefixσ⟩
  obtain ⟨υ, hrLoad, hregistersυ,
    hrawυ, hinυ, houtυ⟩ :=
    (loadRawBooleanGate_spec C i
      (by omega) hinputs hgates) σ
      ⟨hrawσ, hcursorσ⟩
  have hbaseυ : υ.vars "block.baseWires" =
      baseWires := by
    rw [hrLoad.frame_var "block.baseWires"
      (by decide)]
    exact hbaseσ
  have hprefixυ :
      PrefixFilled (previousWireWords C baseWires)
        (υ.arrs "block.previousWire") i.val := by
    have harr := hrLoad.frame_arr
      "block.previousWire" (by decide)
    simpa [harr] using hprefixσ
  obtain ⟨θ, hrBase, hblockBaseθ,
    hbaseθ, hcursorθ, harrθ,
    hinBaseθ, houtBaseθ⟩ :=
    (prepareBoolBlockBase_spec B baseWires
      i.val hB hwhole) υ
      ⟨hbaseυ, hregistersυ.1⟩
  have hkindθ : θ.vars "source.kind" =
      boolKind (C.circuit.gate i) := by
    rw [hrBase.frame_var "source.kind"
      (by decide)]
    exact hregistersυ.2.1
  have hprefixθ :
      PrefixFilled (previousWireWords C baseWires)
        (θ.arrs "block.previousWire") i.val := by
    simpa [harrθ] using hprefixυ
  obtain ⟨lambdaState, hrSlot, hslotAfter,
    hkindAfter, harrAfter, hinAfter, houtAfter⟩ :=
    (prepareResultSlot_spec B
      (boolKind (C.circuit.gate i)) hB
      (boolKind_lt_seven _)) θ hkindθ
  have hbaseAfter : lambdaState.vars "block.base" =
      baseWires + 9 * i.val := by
    rw [hrSlot.frame_var "block.base" (by decide)]
    exact hblockBaseθ
  have hcursorAfter : lambdaState.vars "raw.gate.i" = i.val := by
    rw [hrSlot.frame_var "raw.gate.i"
      (by decide)]
    exact hcursorθ
  have hbaseWiresAfter : lambdaState.vars "block.baseWires" =
      baseWires := by
    rw [hrSlot.frame_var "block.baseWires"
      (by decide)]
    exact hbaseθ
  have hprefixAfter :
      PrefixFilled (previousWireWords C baseWires)
        (lambdaState.arrs "block.previousWire") i.val := by
    simpa [harrAfter] using hprefixθ
  have haddressB :
      baseWires + 9 * i.val +
        resultSlot (boolKind (C.circuit.gate i))
          < B := by
    have hs := resultSlot_lt_nine
      (boolKind (C.circuit.gate i))
    omega
  obtain ⟨τ, hrStore, hprefixτ,
    hcursorτ, hinτ, houtτ⟩ :=
    (storeResultAddress_spec C baseWires i
      hgates haddressB) lambdaState
      ⟨hcursorAfter, hbaseAfter, hslotAfter,
        hprefixAfter⟩
  have hrawτ : RawSourceDescriptorArrays C τ := by
    rcases hrawυ with ⟨hk, ha0, ha1, ho⟩
    have hrawAfter : RawSourceDescriptorArrays C lambdaState := by
      simpa [RawSourceDescriptorArrays,
        harrAfter, harrθ] using
        (show RawSourceDescriptorArrays C υ
          from ⟨hk, ha0, ha1, ho⟩)
    rcases hrawAfter with ⟨hkAfter, ha0After,
      ha1After, hoAfter⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrStore.frame_arr "raw.kind" (by decide)]
      exact hkAfter
    · rw [hrStore.frame_arr "raw.arg0" (by decide)]
      exact ha0After
    · rw [hrStore.frame_arr "raw.arg1" (by decide)]
      exact ha1After
    · rw [hrStore.frame_arr "raw.output" (by decide)]
      exact hoAfter
  have hbaseWiresτ : τ.vars "block.baseWires" =
      baseWires := by
    rw [hrStore.frame_var "block.baseWires"
      (by decide)]
    exact hbaseWiresAfter
  refine ⟨τ, ?_, hrawτ, hcursorτ,
    hprefixτ, hbaseWiresτ, ?_, ?_⟩
  · have hclock : 9 + (6 + ((4 * resultSlotDecision.height + 2) + 7)) =
        15 + (4 * resultSlotDecision.height + 2) + 7 := by omega
    simpa only [producePreviousWireCell, hclock] using
      hrLoad.seq (hrBase.seq
        (hrSlot.seq hrStore))
  · rw [hinτ, hinAfter, hinBaseθ, hinυ]
  · rw [houtτ, houtAfter, houtBaseθ, houtυ]

end StrongSpernerBoolBlockResultStepRAM
end FairDivision.FE.Hardness
