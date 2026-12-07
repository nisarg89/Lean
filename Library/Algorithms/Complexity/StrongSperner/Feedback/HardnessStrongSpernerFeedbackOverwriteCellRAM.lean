import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackPrepareRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorOverwriteRAM
import Mathlib.Tactic

/-!
# One physical feedback companion-gate overwrite

The fixed command prepares the replacement NOT descriptor and performs
six point stores. It does not search the finite typed circuit at run
time; the flat unary input index and selected-wire array determine all
addresses and fields.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFeedbackOverwriteCellRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerFeedbackNumeric
open StrongSpernerFeedbackPrepareRAM
open StrongSpernerDescriptorOverwriteRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

/-- Uniform feedback source command for one flat unary-root index. -/
def overwriteFeedbackCell : Com :=
  .seq prepareFeedbackDescriptor
    storePreparedDescriptor

/-- At one companion address, every descriptor column is changed to
the selected sorted-wire NOT gate and all other columns are retained. -/
theorem overwriteFeedbackCell_spec
    {N M gates q B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M →
      Fin (q + 1))
    (i : Fin N × Fin M)
    (hB : 13 < B)
    (hNM : N * M < B)
    (hWires :
      C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5 < B)
    (hGates :
      C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5 < B) :
    Spec B
      (fun σ =>
        σ.vars "feedback.i" =
          (finProdFinEquiv i).val ∧
        σ.arrs "feedback.selectedWire" =
          selectedWireWords C hM rank ∧
        (∀ f : DescriptorField,
          (σ.arrs f.arrayName).length =
            C.labelStageGates q +
              (N * paperSorterSteps
                (q + 1)) * 5))
      overwriteFeedbackCell
      (fun σ τ =>
        (∀ f : DescriptorField,
          τ.arrs f.arrayName =
            (σ.arrs f.arrayName).set
              (C.feedbackGateAddress
                (q := q) i).val
              (f.value
                (C.feedbackReplacement
                  hM rank i))) ∧
        τ.arrs "feedback.selectedWire" =
          selectedWireWords C hM rank ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      41 := by
  intro σ ⟨hindexσ,
    hselectedσ, hlengthσ⟩
  obtain ⟨υ, rPrep, hcursorυ,
    hregisterυ, hArrυ,
    hinυ, houtυ⟩ :=
    (prepareFeedbackDescriptor_spec
      C hM rank i hB hNM
      hWires hGates)
      σ ⟨hindexσ, hselectedσ⟩
  have hcapacity :
      ∀ f : DescriptorField,
        (C.feedbackGateAddress
          (q := q) i).val <
          (υ.arrs f.arrayName).length := by
    intro f
    rw [hArrυ, hlengthσ f]
    exact (C.feedbackGateAddress
      (q := q) i).isLt
  obtain ⟨τ, rStore, hpoint,
    _, hinτ, houtτ⟩ :=
    storePreparedDescriptor_overwrite
      (C.feedbackReplacement hM rank i)
      (C.feedbackGateAddress
        (q := q) i).val υ
      (by omega : 3 < B)
      hWires
      ((C.feedbackGateAddress
        (q := q) i).isLt.trans
          hGates)
      hcursorυ hregisterυ
      hcapacity
  have hselectedτ :
      τ.arrs "feedback.selectedWire" =
        selectedWireWords C hM rank := by
    rw [rStore.frame_arr
      "feedback.selectedWire"
        (by decide)]
    rw [hArrυ]
    exact hselectedσ
  exact ⟨τ,
    by simpa [overwriteFeedbackCell]
      using rPrep.seq rStore,
    by intro f; rw [hpoint f, hArrυ],
    hselectedτ,
    by simpa [hinτ] using hinυ,
    by simpa [houtτ] using houtυ⟩

end StrongSpernerFeedbackOverwriteCellRAM
end FairDivision.FE.Hardness
