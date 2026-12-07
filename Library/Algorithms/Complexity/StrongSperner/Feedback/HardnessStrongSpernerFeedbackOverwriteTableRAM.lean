import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackOverwriteCellRAM
import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackColumnTargets
import Mathlib.Tactic

/-!
# All physical feedback companion-gate replacements

The fixed loop scans flat unary inputs from zero to `N*M-1`. Each
iteration overwrites one old companion-producing NOT gate with the
selected sorter-wire NOT descriptor. The final six numeric columns
are the exact computable paper feedback circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFeedbackOverwriteTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerFeedbackNumeric
open StrongSpernerFeedbackOverwriteCellRAM
open StrongSpernerFeedbackColumnTargets
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

/-- One exact six-column replacement, then increment the flat cursor. -/
def feedbackOverwriteBody : Com :=
  .seq overwriteFeedbackCell
    (.assign "feedback.i"
      (.add (.var "feedback.i")
        (.lit 1)))

def overwriteAllFeedbackGates : Com :=
  .seq (.assign "feedback.i" (.lit 0))
    (.while (.lt (.var "feedback.i") (.var "feedback.i.limit")) feedbackOverwriteBody)

private def Invariant
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M →
      Fin (q + 1))
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "feedback.i" ≤ N * M ∧
    ρ.vars "feedback.i.limit" = N * M ∧
    ρ.arrs "feedback.selectedWire" =
      selectedWireWords C hM rank ∧
    (∀ f : DescriptorField,
      ρ.arrs f.arrayName =
        fieldPrefix C hM rank f
          (ρ.vars "feedback.i")) ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

/-- The completed feedback pass reaches the exact six descriptor
arrays of `strongSpernerFeedbackCircuitFin`. -/
theorem overwriteAllFeedbackGates_spec
    {N M gates q B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M →
      Fin (q + 1))
    (hB : 13 < B)
    (hNM : N * M < B)
    (hWires :
      C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5 < B)
    (hGates :
      C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5 < B) :
    let D := strongSpernerFeedbackCircuitFin
      C hM rank
    Spec B
      (fun σ =>
        σ.vars "feedback.i.limit" = N * M ∧
        σ.arrs "feedback.selectedWire" =
          selectedWireWords C hM rank ∧
        GateDescriptorArrays
          (freePurifyStrongSpernerSorterCircuit
            C hM q) σ)
      overwriteAllFeedbackGates
      (fun σ τ =>
        GateDescriptorArrays D τ ∧
        τ.arrs "feedback.selectedWire" =
          selectedWireWords C hM rank ∧
        τ.vars "feedback.i" = N * M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((41 + 4 + 4) * (N * M) + 6) := by
  dsimp
  intro σ ⟨hlimitσ,
    hselectedσ, hbaseσ⟩
  let D := strongSpernerFeedbackCircuitFin
    C hM rank
  let I := Invariant C hM rank
    σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "feedback.i" < N * M)
      feedbackOverwriteBody
      (fun ρ θ => I θ ∧
        θ.vars "feedback.i" =
          ρ.vars "feedback.i" + 1)
      (41 + 4) := by
    intro ρ ⟨⟨hle, hlimitρ,
      hselectedρ, hfieldρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "feedback.i"
    let t : Fin (N * M) := ⟨k, hlt⟩
    let i : Fin N × Fin M :=
      finProdFinEquiv.symm t
    have hflat :
        (finProdFinEquiv i).val = k := by
      change (finProdFinEquiv (finProdFinEquiv.symm t)).val = t.val
      rw [Equiv.apply_symm_apply]
    have hlength : ∀ f : DescriptorField,
        (ρ.arrs f.arrayName).length =
          C.labelStageGates q +
            (N * paperSorterSteps
              (q + 1)) * 5 := by
      intro f
      rw [hfieldρ f]
      exact fieldPrefix_length
        C hM rank f k
    obtain ⟨υ, rCell, hpointυ,
      hselectedυ, hinυ, houtυ⟩ :=
      (overwriteFeedbackCell_spec
        C hM rank i hB hNM
        hWires hGates)
        ρ ⟨hflat.symm, hselectedρ,
          hlength⟩
    have eNext :
        (Expr.add (.var "feedback.i")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      have hreg : υ.vars "feedback.i" = k := by
        rw [rCell.frame_var
          "feedback.i" (by decide)]
      have eCursor : (Expr.var "feedback.i").evalB B υ = some k := by
        have hBound : υ.vars "feedback.i" < B := hreg.symm ▸ t.isLt.trans hNM
        simpa only [hreg] using evalB_var (B := B) (σ := υ) (x := "feedback.i") hBound
      exact evalB_bin (op := .add) eCursor
        (evalB_lit (by omega : 1 < B)) (by change k + 1 < B; omega)
    let θ := υ.setVar "feedback.i" (k + 1)
    have rIncrement : Run B
        (.assign "feedback.i"
          (.add (.var "feedback.i")
            (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody : Run B feedbackOverwriteBody
        ρ θ (41 + 4) := by
      simpa [feedbackOverwriteBody]
        using rCell.seq rIncrement
    have hfieldθ : ∀ f : DescriptorField,
        θ.arrs f.arrayName =
          fieldPrefix C hM rank f
            (k + 1) := by
      intro f
      rw [show θ.arrs f.arrayName =
        υ.arrs f.arrayName by
          simp [θ],
        hpointυ f,
        hfieldρ f]
      simpa [i, t, hflat,
        flatAddress, flatReplacement]
        using (fieldPrefix_step
          C hM rank f k hlt).symm
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, hfieldθ,
        ?_, ?_⟩
      · rw [rBody.frame_var
          "feedback.i.limit" (by decide)]
        exact hlimitρ
      · simpa [θ] using hselectedυ
      · exact rBody.frame_inp
          (by decide) |>.trans hinρ
      · exact rBody.out_eq
          (by decide) |>.trans houtρ
    exact ⟨θ, rBody, hIθ,
      by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "feedback.i" ≤ N * M :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "feedback.i.limit" =
        N * M :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "feedback.i" "feedback.i.limit"
    I (N * M) (41 + 4) hNM
    hle hcount hstep
  have hpre : I
      (σ.setVar "feedback.i" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hlimitσ
    · simpa [Env.setVar] using hselectedσ
    · intro f
      change σ.arrs f.arrayName = fieldPrefix C hM rank f 0
      rw [fieldPrefix_zero]
      rcases hbaseσ with
        ⟨h0, h1, ha, hu, hv, hw⟩
      have hfield : σ.arrs f.arrayName =
          f.table
            (freePurifyStrongSpernerSorterCircuit
              C hM q) := by
        cases f with
        | tag0 =>
            simpa [DescriptorField.table,
              DescriptorField.value,
              DescriptorField.arrayName,
              tag0Table] using h0
        | tag1 =>
            simpa [DescriptorField.table,
              DescriptorField.value,
              DescriptorField.arrayName,
              tag1Table] using h1
        | arity =>
            simpa [DescriptorField.table,
              DescriptorField.value,
              DescriptorField.arrayName,
              arityTable] using ha
        | first =>
            simpa [DescriptorField.table,
              DescriptorField.value,
              DescriptorField.arrayName,
              firstAddressTable] using hu
        | second =>
            simpa [DescriptorField.table,
              DescriptorField.value,
              DescriptorField.arrayName,
              secondAddressTable] using hv
        | third =>
            simpa [DescriptorField.table,
              DescriptorField.value,
              DescriptorField.arrayName,
              thirdAddressTable] using hw
      exact hfield
  obtain ⟨τ, hr, hIτ,
    hcursorτ⟩ := hloop σ hpre
  rcases hIτ with
    ⟨_, _, hselectedτ,
      hfieldτ, hinτ, houtτ⟩
  have hfinal : GateDescriptorArrays D τ := by
    have hfield : ∀ f : DescriptorField,
        τ.arrs f.arrayName =
          f.table D := by
      intro f
      rw [hfieldτ f,
        hcursorτ]
      exact fieldPrefix_full C hM rank f
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [DescriptorField.table,
        DescriptorField.value,
        DescriptorField.arrayName,
        tag0Table] using hfield .tag0
    · simpa [DescriptorField.table,
        DescriptorField.value,
        DescriptorField.arrayName,
        tag1Table] using hfield .tag1
    · simpa [DescriptorField.table,
        DescriptorField.value,
        DescriptorField.arrayName,
        arityTable] using hfield .arity
    · simpa [DescriptorField.table,
        DescriptorField.value,
        DescriptorField.arrayName,
        firstAddressTable] using hfield .first
    · simpa [DescriptorField.table,
        DescriptorField.value,
        DescriptorField.arrayName,
        secondAddressTable] using hfield .second
    · simpa [DescriptorField.table,
        DescriptorField.value,
        DescriptorField.arrayName,
        thirdAddressTable] using hfield .third
  exact ⟨τ,
    by simpa [overwriteAllFeedbackGates]
      using hr,
    hfinal, hselectedτ,
    hcursorτ, hinτ, houtτ⟩

end StrongSpernerFeedbackOverwriteTableRAM
end FairDivision.FE.Hardness
