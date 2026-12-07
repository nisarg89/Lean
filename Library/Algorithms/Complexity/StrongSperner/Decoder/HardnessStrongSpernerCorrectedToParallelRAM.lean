import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderToCorrectedLabelRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelSeparateBankRAM
import Mathlib.Tactic

/-!
# Corrected label bank to the parallel Boolean gate bank

Three fixed scalar assignments switch the generic copier from its
prior decoder/coordinate settings to the paper's `q+1` corrected-label
copies. The copier writes the distinct `parallel.*` bank.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedToParallelRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerParallelSeparateBankRAM
open StrongSpernerDecoderToCorrectedLabelRAM
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerRawGateArraysRAM
open StrongSpernerCorrectedParallelBlockRAM

/-- Physical switch from decoder-local copy scalars to the copied
corrected-label circuit's own count and wire dimensions. -/
def setupParallelCorrectedCopyScalars : Com :=
  .seq (.assign "parallel.copy.count"
      (.var "sorter.copy.limit"))
    (.seq (.assign "label.input.count"
        (.var "paper.nm"))
      (.assign "label.gate.count"
        (.var "sorter.correctedGates")))

/-- The three words are already computed by the earlier public
numeric and corrected-label scalar programs. -/
theorem setupParallelCorrectedCopyScalars_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ)
    (hK : q + 1 < B)
    (hNM : N * M < B)
    (hCorrected : C.correctedUnaryGates < B) :
    Spec B
      (fun σ =>
        σ.vars "sorter.copy.limit" = q + 1 ∧
        σ.vars "paper.nm" = N * M ∧
        σ.vars "sorter.correctedGates" =
          C.correctedUnaryGates)
      setupParallelCorrectedCopyScalars
      (fun _ τ =>
        τ.vars "parallel.copy.count" = q + 1 ∧
        τ.vars "label.input.count" = N * M ∧
        τ.vars "label.gate.count" =
          C.correctedUnaryGates)
      6 := by
  intro σ ⟨hKσ, hNMσ, hCorrectedσ⟩
  dsimp [setupParallelCorrectedCopyScalars]
  run_vcg
  all_goals simp_all <;> omega

@[simp] theorem parallelBankSwap_labelKind :
    parallelBankSwap "label.kind" =
      "label.kind" := by decide
@[simp] theorem parallelBankSwap_labelArg0 :
    parallelBankSwap "label.arg0" =
      "label.arg0" := by decide
@[simp] theorem parallelBankSwap_labelArg1 :
    parallelBankSwap "label.arg1" =
      "label.arg1" := by decide

/-- An immutable corrected-label bank is unaffected by the three
parallel raw-bank swaps. -/
theorem labelArrays_parallelRename_iff
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (σ : Env) :
    LabelBoolGateArrays Q
        (RAMArrayBankRename.renameEnv
          parallelBankSwap.symm σ) ↔
      LabelBoolGateArrays Q σ := by
  simp [LabelBoolGateArrays,
    RAMArrayBankRename.renameEnv,
    parallelBankSwap_labelKind,
    parallelBankSwap_labelArg0,
    parallelBankSwap_labelArg1]

/-- Exact short-copy cost and exact `parallel.*` table. The source
state may already hold the raw source, full decoder, and corrected
label banks. -/
def setupAndCopyCorrectedParallel : Com :=
  .seq setupParallelCorrectedCopyScalars
    copyCorrectedParallelSeparate

structure ParallelCopyWordBounds
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q B : ℕ) : Prop where
  wordNine : 9 < B
  copies : q + 1 < B
  inputs : N * M < B
  gateBound : C.correctedUnaryGates < B
  copiedInputs : (q + 1) * (N * M) < B
  copiedGates :
    (q + 1) * C.correctedUnaryGates < B
  shiftedOperands : ∀ copy : Fin (q + 1),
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
      C.correctedUnaryGates * copy.val < B

theorem setupAndCopyCorrectedParallel_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (h : ParallelCopyWordBounds C hM q B) :
    let Q := C.unaryCorrectedLabelCircuit hM
    let P := correctedParallelLabelCircuit C hM q
    Spec B
      (fun σ =>
        LabelBoolGateArrays Q σ ∧
        σ.vars "sorter.copy.limit" = q + 1 ∧
        σ.vars "paper.nm" = N * M ∧
        σ.vars "sorter.correctedGates" =
          C.correctedUnaryGates ∧
        (σ.arrs "parallel.kind").length =
          (q + 1) * C.correctedUnaryGates ∧
        (σ.arrs "parallel.arg0").length =
          (q + 1) * C.correctedUnaryGates ∧
        (σ.arrs "parallel.arg1").length =
          (q + 1) * C.correctedUnaryGates)
      setupAndCopyCorrectedParallel
      (fun σ τ =>
        ParallelBoolGateArrays P τ ∧
        LabelBoolGateArrays Q τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (6 + (((58 * C.correctedUnaryGates + 10) + 4)
        * (q + 1) + 6)) := by
  dsimp
  intro σ ⟨hLabelσ, hCopiesσ,
    hNMσ, hCorrectedσ,
    hKindLengthσ, hArg0Lengthσ,
    hArg1Lengthσ⟩
  obtain ⟨υ, rScalars, hCopiesυ,
    hInputsυ, hGatesυ⟩ :=
    (setupParallelCorrectedCopyScalars_spec
      C q h.copies h.inputs h.gateBound)
      σ ⟨hCopiesσ, hNMσ,
        hCorrectedσ⟩
  have hLabelυ : LabelBoolGateArrays
      (C.unaryCorrectedLabelCircuit hM) υ := by
    rcases hLabelσ with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [rScalars.frame_arr "label.kind"
        (by decide)]
      exact hk
    · rw [rScalars.frame_arr "label.arg0"
        (by decide)]
      exact ha0
    · rw [rScalars.frame_arr "label.arg1"
        (by decide)]
      exact ha1
  obtain ⟨τ, rCopy, hParallelτ,
    hLabelRenamedτ, _, hinτ,
    houtτ⟩ :=
    (copyCorrectedParallelSeparate_spec
      C hM q h.wordNine h.copies
      h.inputs h.gateBound h.copiedInputs
      h.copiedGates h.shiftedOperands)
      υ (by
        change LabelBoolGateArrays
            (C.unaryCorrectedLabelCircuit hM)
            (RAMArrayBankRename.renameEnv
              parallelBankSwap.symm υ) ∧
          υ.vars "parallel.copy.count" = q + 1 ∧
          υ.vars "label.input.count" = N * M ∧
          υ.vars "label.gate.count" =
            C.correctedUnaryGates ∧
          (υ.arrs "parallel.kind").length =
            (q + 1) * C.correctedUnaryGates ∧
          (υ.arrs "parallel.arg0").length =
            (q + 1) * C.correctedUnaryGates ∧
          (υ.arrs "parallel.arg1").length =
            (q + 1) * C.correctedUnaryGates
        refine ⟨(labelArrays_parallelRename_iff
            _ υ).2 hLabelυ,
          hCopiesυ, hInputsυ, hGatesυ,
          ?_, ?_, ?_⟩
        · rw [rScalars.frame_arr
            "parallel.kind" (by decide)]
          exact hKindLengthσ
        · rw [rScalars.frame_arr
            "parallel.arg0" (by decide)]
          exact hArg0Lengthσ
        · rw [rScalars.frame_arr
            "parallel.arg1" (by decide)]
          exact hArg1Lengthσ)
  have hLabelτ : LabelBoolGateArrays
      (C.unaryCorrectedLabelCircuit hM) τ :=
    (labelArrays_parallelRename_iff _ τ).1
      hLabelRenamedτ
  refine ⟨τ, ?_, hParallelτ,
    hLabelτ, ?_, ?_⟩
  · simpa [setupAndCopyCorrectedParallel]
      using rScalars.seq rCopy
  · exact hinτ.trans
      (rScalars.frame_inp (by decide))
  · exact houtτ.trans
      (rScalars.out_eq (by decide))

end StrongSpernerCorrectedToParallelRAM
end FairDivision.FE.Hardness
