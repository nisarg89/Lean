import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerThreeBankRotationRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericDescriptorCopyTableRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterDescriptorPrefix
import Mathlib.Tactic

/-!
# Physical preliminary-to-sorter descriptor prefix

The rotated preliminary writer fills the intermediate `base.*` bank.
A fixed scalar copy sets the prefix length. The generic six-column
loop then copies the complete preliminary gate table into the
sorter-length final `source.*` bank. This is the exact physical
precondition of the sorter append loop.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPaperSorterPrefixPhysicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerThreeBankRotationRAM
open StrongSpernerBaseDescriptorCopyTableRAM
open StrongSpernerGenericDescriptorCopyTableRAM
open StrongSpernerCorrectedParallelBlockRAM
open StrongSpernerBaseSeparateBankRAM
open StrongSpernerSorterDescriptorPrefix
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerBoolResultSlotRAM
open StrongSpernerBoolBlockSlotsRAM
open RAMArrayBankRename

private def baseWires (N M q : ℕ) : ℕ :=
  (12 + (N * M) * 2) +
    (N * M) * (q * 2)
private def baseGates (N M q : ℕ) : ℕ :=
  (11 + (N * M) * 2) +
    (N * M) * q
private def boolGates
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) : ℕ :=
  (q + 1) * C.correctedUnaryGates

/-- RAM cost of the already written preliminary producer, including
its short-to-intermediate six-column prefix copy. -/
def preliminaryCost
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) : ℕ :=
  (32 * baseGates N M q + 6) +
    (((9 + 6 +
      (4 * resultSlotDecision.height + 2) +
      7 + 8) * boolGates C q + 6) +
    ((((boolBlockGateBudget + 12) * 9 + 6) +
      8) * boolGates C q + 6))

/-- Prepared input contract for the rotated command. It describes
physical `root.*`, `base.*`, and `parallel.*` arrays through the
inverse bank view, with no array contents supplied by an oracle. -/
def RotatedPaperReady
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (σ : Env) : Prop :=
  let ρ := renameEnv threeBankRotation.symm σ
  let base := freePurifyCircuit N M q
  let Q := correctedParallelLabelCircuit C hM q
  let input := correctedParallelInputWire N M q
  let zero := purifyChainWireCode
    (12 + (N * M) * 2) N M q
    (.inl (freeRootZero N M))
  let one := purifyChainWireCode
    (12 + (N * M) * 2) N M q
    (.inl (freeRootOne N M))
  BaseDescriptorArrays base ρ ∧
    StrongSpernerParallelSeparateBankRAM.ParallelBoolGateArrays
      Q ρ ∧
    ρ.vars "base.gate.count" =
      baseGates N M q ∧
    DescriptorPrefixes
      (freePurifyStrongSpernerCircuit
        C hM q) 0 ρ ∧
    ρ.vars "raw.gate.count" =
      boolGates C q ∧
    ρ.vars "block.baseWires" =
      baseWires N M q ∧
    (ρ.arrs "block.previousWire").length =
      boolGates C q ∧
    ρ.vars "block.zero" =
      (boolBlockWireCode
        (baseWires N M q) (boolGates C q)
        (.inl zero)).val ∧
    ρ.vars "block.one" =
      (boolBlockWireCode
        (baseWires N M q) (boolGates C q)
        (.inl one)).val ∧
    ρ.arrs "block.inputWire" =
      List.ofFn (fun a : Fin ((q + 1) *
        (N * M)) =>
        (boolBlockWireCode
          (baseWires N M q) (boolGates C q)
          (.inl (input a))).val) ∧
    ρ.vars "block.slot.count" = 9

/-- The fixed command from the intermediate bank to the final sorter
prefix includes one scalar assignment and the explicit six-column
copy loop. -/
def producePaperSorterPrefix : Com :=
  .seq producePaperPreliminaryRotated
    (.seq
      (.assign "base.gate.count"
        (.var "source.gate.i"))
      copyAllBaseDescriptors)

/-- The physical final `source.*` bank has the sorter circuit's exact
full length throughout; its prefix is correct through every old gate.
The copied prefix has a separate explicit `32 * oldGates + 6` cost. -/
theorem producePaperSorterPrefix_spec
    {N M gates q B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (hB : 9 < B)
    (hBaseGatesB : baseGates N M q < B)
    (hinputs : (q + 1) * (N * M) < B)
    (hgates : boolGates C q < B)
    (hwhole :
      baseWires N M q +
        9 * boolGates C q + 8 < B)
    (hwires :
      baseWires N M q +
        boolGates C q * 9 < B)
    (hPrelimGatesB :
      C.labelStageGates q < B)
    (hSorterWiresB :
      C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5 < B) :
    let old := freePurifyStrongSpernerCircuit
      C hM q
    let D := freePurifyStrongSpernerSorterCircuit
      C hM q
    Spec B
      (fun σ =>
        RotatedPaperReady C hM q σ ∧
        DescriptorPrefixes D 0 σ)
      producePaperSorterPrefix
      (fun σ τ =>
        BaseDescriptorArrays old τ ∧
        DescriptorPrefixes D
          (C.labelStageGates q) τ ∧
        τ.vars "source.gate.i" =
          C.labelStageGates q ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (preliminaryCost C q + 2 +
        (32 * C.labelStageGates q + 6)) := by
  dsimp
  intro σ ⟨hReadyσ, hFinalEmptyσ⟩
  let old : PureCircuit (C.labelStageWires q) (C.labelStageGates q) :=
    freePurifyStrongSpernerCircuit C hM q
  let D := freePurifyStrongSpernerSorterCircuit
    C hM q
  have hPrelimOutputGatesB :
      baseGates N M q +
        boolGates C q * 9 < B := by
    dsimp [baseGates, boolGates] at *
    simpa [StrongSpernerCircuit.labelStageGates]
      using hPrelimGatesB
  obtain ⟨υ, rPrelim, hArraysυ,
    hCursorυ, _, hinυ,
    houtυ⟩ :=
    (producePaperPreliminaryRotated_certificate
      C hM hB hBaseGatesB
      hinputs hgates hwhole
      hwires hPrelimOutputGatesB)
      σ hReadyσ
  have rRotated : Run B producePaperPreliminaryRotated σ υ (preliminaryCost C q) := rPrelim
  have hinRotated : υ.inp = σ.inp := by simpa only [renameEnv] using hinυ
  have houtRotated : υ.out = σ.out := by simpa only [renameEnv] using houtυ
  have hBaseυ : BaseDescriptorArrays old υ :=
    (rotatedPreliminaryArrays_iff old υ).mp
      hArraysυ
  have hFinalEmptyυ :
      DescriptorPrefixes D 0 υ := by
    intro f
    rw [rotatedPreliminary_preserves_final_bank
      rPrelim f]
    exact hFinalEmptyσ f
  have hCursorValueυ :
      υ.vars "source.gate.i" =
        C.labelStageGates q := by
    exact hCursorυ
  have eCount :
      (Expr.var "source.gate.i").evalB B υ =
        some (C.labelStageGates q) := by
    simpa [hCursorValueυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "source.gate.i")
        (by simpa [hCursorValueυ]
          using hPrelimGatesB))
  let θ := υ.setVar "base.gate.count"
    (C.labelStageGates q)
  have rCount : Run B
      (.assign "base.gate.count"
        (.var "source.gate.i"))
      υ θ 2 := by
    simpa [θ, Expr.size] using
      Run.assign eCount
  have hGateCount :
      C.labelStageGates q ≤
        C.labelStageGates q +
          (N * paperSorterSteps (q + 1)) * 5 :=
    Nat.le_add_right _ _
  obtain ⟨τ, rCopy, hFinalCursorτ,
    hOldτ, hPrefixτ,
    hinτ, houtτ⟩ :=
    (copyAllBaseDescriptors_general_spec
      old D hGateCount
      (paperSorter_descriptor_prefix_at
        C hM q)
      (by omega : 3 < B)
      hPrelimGatesB hSorterWiresB)
      θ ⟨by rfl, hBaseυ, hFinalEmptyυ⟩
  have hinCount : θ.inp = υ.inp := rfl
  have houtCount : θ.out = υ.out := rfl
  have hClock :
      preliminaryCost C q + (2 + (32 * C.labelStageGates q + 6)) =
        preliminaryCost C q + 2 + (32 * C.labelStageGates q + 6) :=
    (Nat.add_assoc _ _ _).symm
  have rAll : Run B producePaperSorterPrefix σ τ
      (preliminaryCost C q + (2 + (32 * C.labelStageGates q + 6))) :=
    rRotated.seq (rCount.seq rCopy)
  exact ⟨τ, hClock ▸ rAll, hOldτ, hPrefixτ, hFinalCursorτ,
    hinτ.trans (hinCount.trans hinRotated), houtτ.trans (houtCount.trans houtRotated)⟩

end StrongSpernerPaperSorterPrefixPhysicalRAM
end FairDivision.FE.Hardness
