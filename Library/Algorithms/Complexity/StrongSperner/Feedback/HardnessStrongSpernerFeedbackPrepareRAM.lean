import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackNumeric
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed feedback replacement descriptor preparation

For the current flat unary-root index, this command computes the old
companion gate address, companion wire address, and selected sorted
input wire. It fills the six scalar descriptor registers of the new
NOT gate, ready for a six-column overwrite.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFeedbackPrepareRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerFeedbackNumeric
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

/-- A uniform eight-assignment program for every unary root. -/
def prepareFeedbackDescriptor : Com :=
  .seq
    (.assign "feedback.twice"
      (.mul (.lit 2) (.var "feedback.i")))
    (.seq
      (.assign "source.gate.i"
        (.add (.lit 12)
          (.var "feedback.twice")))
      (.seq
        (.assign "gate.v"
          (.add (.lit 13)
            (.var "feedback.twice")))
        (.seq
          (.assign "gate.u"
            (.get "feedback.selectedWire"
              (.var "feedback.i")))
          (.seq
            (.assign "gate.bit0" (.lit 0))
            (.seq
              (.assign "gate.bit1" (.lit 0))
              (.seq
                (.assign "gate.arity" (.lit 2))
                (.assign "gate.w" (.lit 0))))))))

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String)
    (v : ℕ) (hv : v < B)
    (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

/-- The physical registers identify the exact replacement gate of
the finite paper feedback circuit. -/
theorem prepareFeedbackDescriptor_spec
    {N M gates q B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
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
          selectedWireWords C hM rank)
      prepareFeedbackDescriptor
      (fun σ τ =>
        τ.vars "source.gate.i" =
          (C.feedbackGateAddress
            (q := q) i).val ∧
        DescriptorRegisters
          (C.feedbackReplacement hM rank i)
          τ ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      23 := by
  intro σ ⟨hindexσ, hselectedσ⟩
  let t := (finProdFinEquiv i).val
  let selected :=
    (C.sortedLabelWire hM i.1
      (rank i)).val
  have ht : t = unaryIndex M i.1.val i.2.val := by
    rcases i with ⟨coordinate, unary⟩
    simp only [t, unaryIndex, StrongSpernerParallelNumericGateArrays.finProdFinEquiv_numeric]
    omega
  have hGateEq : (C.feedbackGateAddress (q := q) i).val = 12 + 2 * t := by
    rw [feedbackGateAddress_numeric, ht, feedbackGateIndex]
    omega
  have hCompanionEq : (C.feedbackCompanion (q := q) i).val = 13 + 2 * t := by
    rw [feedbackCompanion_numeric, ht, feedbackCompanionIndex]
    omega
  have hgateB : 12 + 2 * t < B := by
    rw [← hGateEq]
    exact (C.feedbackGateAddress (q := q) i).isLt.trans hGates
  have htwiceB : 2 * t < B := by omega
  have hcompanionB : 13 + 2 * t < B := by
    rw [← hCompanionEq]
    exact (C.feedbackCompanion (q := q) i).isLt.trans hWires
  have hselectedB : selected < B :=
    (C.sortedLabelWire hM i.1
      (rank i)).isLt.trans hWires
  have eTwice :
      (Expr.mul (.lit 2)
        (.var "feedback.i")).evalB B σ = some (2 * t) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalB_lit (by omega : 2 < B))
        (evalVar σ "feedback.i" t
          ((finProdFinEquiv i).isLt.trans
            hNM) hindexσ)
        htwiceB)
  let σ0 := σ.setVar "feedback.twice"
    (2 * t)
  have r0 : Run B
      (.assign "feedback.twice"
        (.mul (.lit 2)
          (.var "feedback.i"))) σ σ0 4 := by
    simpa [σ0, Expr.size] using
      Run.assign eTwice
  have eGate :
      (Expr.add (.lit 12)
        (.var "feedback.twice")).evalB B σ0 =
          some (12 + 2 * t) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add)
        (evalB_lit (by omega : 12 < B))
        (evalVar σ0 "feedback.twice"
          (2 * t) htwiceB rfl)
        hgateB)
  let σ1 := σ0.setVar "source.gate.i"
    (12 + 2 * t)
  have r1 : Run B
      (.assign "source.gate.i"
        (.add (.lit 12)
          (.var "feedback.twice")))
      σ0 σ1 4 := by
    simpa [σ1, Expr.size] using
      Run.assign eGate
  have eCompanion :
      (Expr.add (.lit 13)
        (.var "feedback.twice")).evalB B σ1 =
          some (13 + 2 * t) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add)
        (evalB_lit (by omega : 13 < B))
        (evalVar σ1 "feedback.twice"
          (2 * t) htwiceB
          (by simp [σ1, σ0]))
        hcompanionB)
  let σ2 := σ1.setVar "gate.v"
    (13 + 2 * t)
  have r2 : Run B
      (.assign "gate.v"
        (.add (.lit 13)
          (.var "feedback.twice")))
      σ1 σ2 4 := by
    simpa [σ2, Expr.size] using
      Run.assign eCompanion
  have hcell :
      (σ2.arrs "feedback.selectedWire")[t]? =
        some selected := by
    have htIndex : t < (selectedWireWords C hM rank).length := by
      rw [selectedWireWords_length]
      exact (finProdFinEquiv i).isLt
    rw [show σ2.arrs "feedback.selectedWire" =
      σ.arrs "feedback.selectedWire" by
        simp [σ2, σ1, σ0],
      hselectedσ,
      List.getElem?_eq_getElem htIndex]
    simpa only [selected, t] using
      congrArg some (selectedWireWords_at C hM rank i)
  have eSelected :
      (Expr.get "feedback.selectedWire"
        (.var "feedback.i")).evalB B σ2 = some selected := by
    exact evalB_get
      (evalVar σ2 "feedback.i" t
        ((finProdFinEquiv i).isLt.trans
          hNM)
        (by simpa [σ2, σ1, σ0, t]
          using hindexσ))
      hcell hselectedB
  let σ3 := σ2.setVar "gate.u" selected
  have r3 : Run B
      (.assign "gate.u"
        (.get "feedback.selectedWire"
          (.var "feedback.i")))
      σ2 σ3 3 := by
    simpa [σ3, Expr.size] using
      Run.assign eSelected
  let σ4 := σ3.setVar "gate.bit0" 0
  have r4 : Run B
      (.assign "gate.bit0" (.lit 0))
      σ3 σ4 2 := by
    simpa [σ4, Expr.size] using
      (Run.assign
        (evalB_lit (by omega : 0 < B)))
  let σ5 := σ4.setVar "gate.bit1" 0
  have r5 : Run B
      (.assign "gate.bit1" (.lit 0))
      σ4 σ5 2 := by
    simpa [σ5, Expr.size] using
      (Run.assign
        (evalB_lit (by omega : 0 < B)))
  let σ6 := σ5.setVar "gate.arity" 2
  have r6 : Run B
      (.assign "gate.arity" (.lit 2))
      σ5 σ6 2 := by
    simpa [σ6, Expr.size] using
      (Run.assign
        (evalB_lit (by omega : 2 < B)))
  let τ := σ6.setVar "gate.w" 0
  have r7 : Run B
      (.assign "gate.w" (.lit 0))
      σ6 τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign
        (evalB_lit (by omega : 0 < B)))
  have hcursor :
      τ.vars "source.gate.i" =
        (C.feedbackGateAddress
          (q := q) i).val := by
    rw [hGateEq]
    simp [τ, σ6, σ5, σ4, σ3, σ2, σ1, σ0]
  have hregisters : DescriptorRegisters
      (C.feedbackReplacement hM rank i) τ := by
    intro f
    cases f <;>
      simp [DescriptorField.registerName, DescriptorField.value,
        StrongSpernerCircuit.feedbackReplacement,
        StrongSpernerGateDescriptorRAM.tag0,
        StrongSpernerGateDescriptorRAM.tag1,
        StrongSpernerGateDescriptorRAM.arity,
        StrongSpernerGateDescriptorRAM.firstAddress,
        StrongSpernerGateDescriptorRAM.secondAddress,
        StrongSpernerGateDescriptorRAM.thirdAddress,
        hCompanionEq,
        τ, σ6, σ5, σ4, σ3,
        σ2, σ1, σ0, selected]
  have rAll := r0.seq (r1.seq
    (r2.seq (r3.seq (r4.seq
      (r5.seq (r6.seq r7))))))
  exact ⟨τ,
    by simpa [prepareFeedbackDescriptor]
      using rAll,
    hcursor, hregisters,
    by simp [τ, σ6, σ5, σ4,
      σ3, σ2, σ1, σ0],
    rAll.frame_inp (by decide),
    rAll.out_eq (by decide)⟩

end StrongSpernerFeedbackPrepareRAM
end FairDivision.FE.Hardness
