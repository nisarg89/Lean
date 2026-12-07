import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockDecisionCorrect
import Mathlib.Tactic

/-!
# Guarded physical input-wire role for a Boolean macro

Only a Boolean input gate reads a raw input-wire address. A fixed tag
test selects either the indexed input wire or the constant zero wire,
which gives the exact role used by the nine-slot macro selector.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockInputRoleRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerBoolBlockDecisionCorrect

def prepareBoolBlockInputRole : Com :=
  .ite (.eq (.var "source.kind") (.lit 0))
    (.assign "block.input"
      (.get "block.inputWire" (.var "source.arg0")))
    (.assign "block.input" (.var "block.zero"))

theorem prepareBoolBlockInputRole_spec
    {inputs gates wires B : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (zero : Fin wires)
    (hB : 7 < B)
    (hinputs : inputs < B)
    (hwires : wires < B) :
    Spec B
      (fun σ =>
        σ.vars "source.kind" = boolKind g ∧
        σ.vars "source.arg0" = boolFirstOperand g ∧
        σ.vars "block.zero" = zero.val ∧
        σ.arrs "block.inputWire" =
          List.ofFn (fun i : Fin inputs =>
            (input i).val))
      prepareBoolBlockInputRole
      (fun σ τ =>
        τ.vars "block.input" =
          (sourceInputWire g input zero).val ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      7 := by
  intro σ ⟨hkind, harg0, hzero, harr⟩
  have hkB : boolKind g < B :=
    (boolKind_lt_seven g).trans (by omega)
  have ek : (Expr.var "source.kind").evalB B σ =
      some (boolKind g) := by
    simpa [hkind] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.kind")
        (by simpa [hkind] using hkB))
  have e0 : (Expr.lit 0).evalB B σ = some 0 :=
    evalB_lit (by omega)
  have econd := evalB_condEq ek e0
  cases g with
  | input i =>
      have htest :
          (Cond.eq (.var "source.kind") (.lit 0)).evalB B σ = some true := by
        simpa [boolKind] using econd
      have hiB : i.val < B := i.isLt.trans hinputs
      have eidx :
          (Expr.var "source.arg0").evalB B σ =
            some i.val := by
        simpa [harg0, boolFirstOperand] using
          (evalB_var (B := B) (σ := σ)
            (x := "source.arg0")
            (by simpa [harg0,
                boolFirstOperand] using hiB))
      have hcell :
          (σ.arrs "block.inputWire")[i.val]? =
            some (input i).val := by
        rw [harr]
        simp [List.getElem?_ofFn, i.isLt]
      have hvalueB : (input i).val < B :=
        (input i).isLt.trans hwires
      have evalue :
          (Expr.get "block.inputWire"
            (.var "source.arg0")).evalB B σ =
              some (input i).val :=
        evalB_get eidx hcell hvalueB
      let τ := σ.setVar "block.input" (input i).val
      have hrAssign : Run B
          (.assign "block.input"
            (.get "block.inputWire"
              (.var "source.arg0")))
          σ τ 3 := by
        simpa [τ, Expr.size] using
          Run.assign evalue
      have hr : Run B prepareBoolBlockInputRole
          σ τ 7 := by
        simpa [prepareBoolBlockInputRole,
          Expr.size] using
          Run.ite_true htest hrAssign
      exact ⟨τ, hr,
        by simp [τ, sourceInputWire],
        by simp [τ], by simp [τ], by simp [τ]⟩
  | constant b =>
      cases b <;>
        simp [boolKind] at econd ⊢
      all_goals
        have htest :
            (Cond.eq (.var "source.kind") (.lit 0)).evalB B σ = some false := by
          simpa [boolKind] using econd
        have hzB : zero.val < B := zero.isLt.trans hwires
        have ez : (Expr.var "block.zero").evalB B σ =
            some zero.val := by
          simpa [hzero] using
            (evalB_var (B := B) (σ := σ)
              (x := "block.zero")
              (by simpa [hzero] using hzB))
        let τ := σ.setVar "block.input" zero.val
        have hrAssign : Run B
            (.assign "block.input" (.var "block.zero"))
            σ τ 2 := by
          simpa [τ, Expr.size] using Run.assign ez
        have hr : Run B prepareBoolBlockInputRole
            σ τ 7 := by
          have hsize :
              (Cond.eq (.var "source.kind")
                (.lit 0)).size = 3 := rfl
          exact (Run.ite_false htest hrAssign).mono
            (by rw [hsize]; omega)
        exact ⟨τ, hr,
          by simp [τ, sourceInputWire],
          by simp [τ], by simp [τ], by simp [τ]⟩
  | negate i =>
      have hneq : boolKind
          (FairDivision.FE.BoolGate.negate i : FairDivision.FE.BoolGate inputs gates) ≠ 0 := by
        simp [boolKind]
      have htest :
          (Cond.eq (.var "source.kind") (.lit 0)).evalB B σ = some false := by
        simpa [hneq] using econd
      have hzB : zero.val < B := zero.isLt.trans hwires
      have ez : (Expr.var "block.zero").evalB B σ =
          some zero.val := by
        simpa [hzero] using
          (evalB_var (B := B) (σ := σ)
            (x := "block.zero")
            (by simpa [hzero] using hzB))
      let τ := σ.setVar "block.input" zero.val
      have hrAssign : Run B
          (.assign "block.input" (.var "block.zero"))
          σ τ 2 := by
        simpa [τ, Expr.size] using Run.assign ez
      have hr : Run B prepareBoolBlockInputRole
          σ τ 7 := by
        have hsize :
            (Cond.eq (.var "source.kind")
              (.lit 0)).size = 3 := rfl
        exact (Run.ite_false htest hrAssign).mono
          (by rw [hsize]; omega)
      exact ⟨τ, hr,
        by simp [τ, sourceInputWire],
        by simp [τ], by simp [τ], by simp [τ]⟩
  | conj i j =>
      have hneq : boolKind
          (FairDivision.FE.BoolGate.conj i j : FairDivision.FE.BoolGate inputs gates) ≠ 0 := by
        simp [boolKind]
      have htest :
          (Cond.eq (.var "source.kind") (.lit 0)).evalB B σ = some false := by
        simpa [hneq] using econd
      have hzB : zero.val < B := zero.isLt.trans hwires
      have ez : (Expr.var "block.zero").evalB B σ =
          some zero.val := by
        simpa [hzero] using
          (evalB_var (B := B) (σ := σ)
            (x := "block.zero")
            (by simpa [hzero] using hzB))
      let τ := σ.setVar "block.input" zero.val
      have hrAssign : Run B
          (.assign "block.input" (.var "block.zero"))
          σ τ 2 := by
        simpa [τ, Expr.size] using Run.assign ez
      have hr : Run B prepareBoolBlockInputRole
          σ τ 7 := by
        have hsize :
            (Cond.eq (.var "source.kind")
              (.lit 0)).size = 3 := rfl
        exact (Run.ite_false htest hrAssign).mono
          (by rw [hsize]; omega)
      exact ⟨τ, hr,
        by simp [τ, sourceInputWire],
        by simp [τ], by simp [τ], by simp [τ]⟩
  | disj i j =>
      have hneq : boolKind
          (FairDivision.FE.BoolGate.disj i j : FairDivision.FE.BoolGate inputs gates) ≠ 0 := by
        simp [boolKind]
      have htest :
          (Cond.eq (.var "source.kind") (.lit 0)).evalB B σ = some false := by
        simpa [hneq] using econd
      have hzB : zero.val < B := zero.isLt.trans hwires
      have ez : (Expr.var "block.zero").evalB B σ =
          some zero.val := by
        simpa [hzero] using
          (evalB_var (B := B) (σ := σ)
            (x := "block.zero")
            (by simpa [hzero] using hzB))
      let τ := σ.setVar "block.input" zero.val
      have hrAssign : Run B
          (.assign "block.input" (.var "block.zero"))
          σ τ 2 := by
        simpa [τ, Expr.size] using Run.assign ez
      have hr : Run B prepareBoolBlockInputRole
          σ τ 7 := by
        have hsize :
            (Cond.eq (.var "source.kind")
              (.lit 0)).size = 3 := rfl
        exact (Run.ite_false htest hrAssign).mono
          (by rw [hsize]; omega)
      exact ⟨τ, hr,
        by simp [τ, sourceInputWire],
        by simp [τ], by simp [τ], by simp [τ]⟩
  | exclusiveOr i j =>
      have hneq : boolKind
          (FairDivision.FE.BoolGate.exclusiveOr i j : FairDivision.FE.BoolGate inputs gates) ≠ 0 := by
        simp [boolKind]
      have htest :
          (Cond.eq (.var "source.kind") (.lit 0)).evalB B σ = some false := by
        simpa [hneq] using econd
      have hzB : zero.val < B := zero.isLt.trans hwires
      have ez : (Expr.var "block.zero").evalB B σ =
          some zero.val := by
        simpa [hzero] using
          (evalB_var (B := B) (σ := σ)
            (x := "block.zero")
            (by simpa [hzero] using hzB))
      let τ := σ.setVar "block.input" zero.val
      have hrAssign : Run B
          (.assign "block.input" (.var "block.zero"))
          σ τ 2 := by
        simpa [τ, Expr.size] using Run.assign ez
      have hr : Run B prepareBoolBlockInputRole
          σ τ 7 := by
        have hsize :
            (Cond.eq (.var "source.kind")
              (.lit 0)).size = 3 := rfl
        exact (Run.ite_false htest hrAssign).mono
          (by rw [hsize]; omega)
      exact ⟨τ, hr,
        by simp [τ, sourceInputWire],
        by simp [τ], by simp [τ], by simp [τ]⟩

end StrongSpernerBoolBlockInputRoleRAM
end FairDivision.FE.Hardness
