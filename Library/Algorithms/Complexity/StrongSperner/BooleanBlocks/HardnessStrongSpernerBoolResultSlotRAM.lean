import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockNumericAddresses
import Mathlib.Tactic

/-!
# Fixed numeric result-slot selector for Boolean macro blocks

The previous-result address array uses only the parsed gate kind.
This fixed four-test decision tree selects slot 1, 6, 5, 8, or 0
as dictated by the nine-gate Boolean macro.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolResultSlotRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBoolBlockNumericAddresses

inductive SlotDecision where
  | leaf (slot : Fin 9)
  | test (kind : Fin 7)
      (yes no : SlotDecision)

def SlotDecision.value (kind : ℕ) :
    SlotDecision → ℕ
  | .leaf slot => slot.val
  | .test code yes no =>
      if kind = code.val then
        yes.value kind else no.value kind

def SlotDecision.compile : SlotDecision → Com
  | .leaf slot =>
      .assign "block.resultSlot" (.lit slot.val)
  | .test code yes no =>
      .ite (.eq (.var "source.kind")
        (.lit code.val))
        yes.compile no.compile

def SlotDecision.height : SlotDecision → ℕ
  | .leaf _ => 0
  | .test _ yes no =>
      1 + max yes.height no.height

theorem SlotDecision.compile_run
    (B : ℕ) (hB : 9 < B)
    (d : SlotDecision) (kind : ℕ)
    (σ : Env)
    (hkind : σ.vars "source.kind" = kind)
    (hkindB : kind < B) :
    ∃ τ,
      Run B d.compile σ τ
        (4 * d.height + 2) ∧
      τ.vars "block.resultSlot" = d.value kind ∧
      τ.vars "source.kind" = kind ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  induction d with
  | leaf slot =>
      have eval : (Expr.lit slot.val).evalB B σ =
          some slot.val :=
        evalB_lit (slot.isLt.trans (by omega))
      let τ := σ.setVar "block.resultSlot" slot.val
      have hr : Run B
          (.assign "block.resultSlot" (.lit slot.val))
          σ τ 2 := by
        simpa [τ, Expr.size] using Run.assign eval
      exact ⟨τ,
        by simpa [SlotDecision.compile,
          SlotDecision.height] using hr,
        by simp [τ, SlotDecision.value],
        by simpa [τ] using hkind,
        by simp [τ], by simp [τ], by simp [τ]⟩
  | test t yes no ihyes ihno =>
      have eKind : (Expr.var "source.kind").evalB B σ =
          some kind := by
        simpa [hkind] using
          (evalB_var (B := B) (σ := σ)
            (x := "source.kind")
            (by simpa [hkind] using hkindB))
      have eCode : (Expr.lit t.val).evalB B σ =
          some t.val :=
        evalB_lit (t.isLt.trans (by omega))
      have econd := evalB_condEq eKind eCode
      have hsize :
          (Cond.eq (.var "source.kind")
            (.lit t.val)).size = 3 := rfl
      by_cases heq : kind = t.val
      · have htest :
            (Cond.eq (.var "source.kind")
              (.lit t.val)).evalB B σ =
                some true := by
          simpa [heq] using econd
        obtain ⟨τ, hr, hslot, hkτ,
          harr, hin, hout⟩ := ihyes
        refine ⟨τ, ?_, ?_, hkτ,
          harr, hin, hout⟩
        · have hcost :
            1 + (Cond.eq (.var "source.kind")
                (.lit t.val)).size +
              (4 * yes.height + 2) ≤
                4 * (SlotDecision.test t yes no).height + 2 := by
            rw [hsize]
            simp only [SlotDecision.height]
            omega
          exact (Run.ite_true htest hr).mono hcost
        · simpa [SlotDecision.value, heq]
            using hslot
      · have htest :
            (Cond.eq (.var "source.kind")
              (.lit t.val)).evalB B σ =
                some false := by
          simpa [heq] using econd
        obtain ⟨τ, hr, hslot, hkτ,
          harr, hin, hout⟩ := ihno
        refine ⟨τ, ?_, ?_, hkτ,
          harr, hin, hout⟩
        · have hcost :
            1 + (Cond.eq (.var "source.kind")
                (.lit t.val)).size +
              (4 * no.height + 2) ≤
                4 * (SlotDecision.test t yes no).height + 2 := by
            rw [hsize]
            simp only [SlotDecision.height]
            omega
          exact (Run.ite_false htest hr).mono hcost
        · simpa [SlotDecision.value, heq]
            using hslot

def resultSlotDecision : SlotDecision :=
  .test 0 (.leaf 1)
    (.test 4 (.leaf 6)
      (.test 5 (.leaf 5)
        (.test 6 (.leaf 8) (.leaf 0))))

theorem resultSlotDecision_value
    (kind : ℕ) (hkind : kind < 7) :
    resultSlotDecision.value kind =
      resultSlot kind := by
  interval_cases kind <;>
    decide

def prepareResultSlot : Com :=
  resultSlotDecision.compile

theorem prepareResultSlot_spec
    (B kind : ℕ) (hB : 9 < B)
    (hkind : kind < 7) :
    Spec B
      (fun σ => σ.vars "source.kind" = kind)
      prepareResultSlot
      (fun σ τ =>
        τ.vars "block.resultSlot" = resultSlot kind ∧
        τ.vars "source.kind" = kind ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (4 * resultSlotDecision.height + 2) := by
  intro σ hk
  obtain ⟨τ, hr, hslot, hkindτ,
    harr, hin, hout⟩ :=
    SlotDecision.compile_run B hB
      resultSlotDecision kind σ hk
      (hkind.trans (by omega))
  exact ⟨τ,
    by simpa [prepareResultSlot] using hr,
    by simpa [resultSlotDecision_value kind hkind]
      using hslot,
    hkindτ, harr, hin, hout⟩

end StrongSpernerBoolResultSlotRAM
end FairDivision.FE.Hardness
