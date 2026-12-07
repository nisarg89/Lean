import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolGateMemoryCore
import Mathlib.Tactic

/-!
# Indexed load of a corrected unary Boolean gate

The parallel-copy pass reads the corrected unary circuit from a
separate immutable `label.*` bank while it writes the larger `raw.*`
bank in copy-major order.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerLabelBoolGateLoadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerGenericBoolGateMemory

def LabelBoolGateArrays
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (σ : Env) : Prop :=
  σ.arrs "label.kind" =
    List.ofFn (fun i : Fin gates => boolKind (Q.gate i)) ∧
  σ.arrs "label.arg0" =
    List.ofFn (fun i : Fin gates =>
      boolFirstOperand (Q.gate i)) ∧
  σ.arrs "label.arg1" =
    List.ofFn (fun i : Fin gates =>
      boolSecondOperand (Q.gate i))

def LabelBoolGateRegisters
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (i : Fin gates) (σ : Env) : Prop :=
  σ.vars "parallel.gate.i" = i.val ∧
  σ.vars "source.kind" = boolKind (Q.gate i) ∧
  σ.vars "source.arg0" =
    boolFirstOperand (Q.gate i) ∧
  σ.vars "source.arg1" =
    boolSecondOperand (Q.gate i)

def loadLabelBooleanGate : Com :=
  .seq
    (.assign "source.kind"
      (.get "label.kind" (.var "parallel.gate.i")))
    (.seq
      (.assign "source.arg0"
        (.get "label.arg0" (.var "parallel.gate.i")))
      (.assign "source.arg1"
        (.get "label.arg1" (.var "parallel.gate.i"))))

theorem evalLabelField
    {gates B : ℕ}
    (i : Fin gates) (σ : Env)
    (a : String) (f : Fin gates → ℕ)
    (hGB : gates < B)
    (harr : σ.arrs a = List.ofFn f)
    (hcursor : σ.vars "parallel.gate.i" = i.val)
    (hvalue : f i < B) :
    (Expr.get a (.var "parallel.gate.i")).evalB B σ =
      some (f i) := by
  have hidx : (Expr.var "parallel.gate.i").evalB B σ =
      some i.val := by
    simpa [hcursor] using
      (evalB_var (B := B) (σ := σ)
        (x := "parallel.gate.i")
        (by simpa [hcursor] using
          i.isLt.trans hGB))
  have hcell : (σ.arrs a)[i.val]? = some (f i) := by
    rw [harr]
    simp [List.getElem?_ofFn, i.isLt]
  exact evalB_get hidx hcell hvalue

theorem loadLabelBoolGate_spec
    {inputs outputs gates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (i : Fin gates)
    (hB : 7 < B)
    (hinputs : inputs < B)
    (hgates : gates < B) :
    Spec B
      (fun σ =>
        LabelBoolGateArrays Q σ ∧
        σ.vars "parallel.gate.i" = i.val)
      loadLabelBooleanGate
      (fun σ τ =>
        LabelBoolGateRegisters Q i τ ∧
        LabelBoolGateArrays Q τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      9 := by
  intro σ ⟨⟨hk, ha0, ha1⟩,
    hcursor⟩
  let g := Q.gate i
  have hkB : boolKind g < B :=
    (boolKind_lt_seven g).trans (by omega)
  obtain ⟨ha0B, ha1B⟩ :=
    boolOperands_bounded g hinputs hgates
      (by omega)
  have eKind :
      (Expr.get "label.kind" (.var "parallel.gate.i")).evalB B σ = some (boolKind g) := by
    exact evalLabelField i σ "label.kind"
      (fun j => boolKind (Q.gate j))
      hgates hk hcursor hkB
  let υ := σ.setVar "source.kind" (boolKind g)
  have rKind : Run B
      (.assign "source.kind"
        (.get "label.kind" (.var "parallel.gate.i")))
      σ υ 3 := by
    simpa [υ, Expr.size] using Run.assign eKind
  have eArg0 :
      (Expr.get "label.arg0" (.var "parallel.gate.i")).evalB B υ = some (boolFirstOperand g) := by
    apply evalLabelField i υ "label.arg0"
      (fun j => boolFirstOperand (Q.gate j))
      hgates
    · simpa [υ] using ha0
    · simpa [υ] using hcursor
    · exact ha0B
  let θ := υ.setVar "source.arg0" (boolFirstOperand g)
  have rArg0 : Run B
      (.assign "source.arg0"
        (.get "label.arg0" (.var "parallel.gate.i")))
      υ θ 3 := by
    simpa [θ, Expr.size] using Run.assign eArg0
  have eArg1 :
      (Expr.get "label.arg1" (.var "parallel.gate.i")).evalB B θ = some (boolSecondOperand g) := by
    apply evalLabelField i θ "label.arg1"
      (fun j => boolSecondOperand (Q.gate j))
      hgates
    · simpa [θ, υ] using ha1
    · simpa [θ, υ] using hcursor
    · exact ha1B
  let τ := θ.setVar "source.arg1"
    (boolSecondOperand g)
  have rArg1 : Run B
      (.assign "source.arg1"
        (.get "label.arg1" (.var "parallel.gate.i")))
      θ τ 3 := by
    simpa [τ, Expr.size] using Run.assign eArg1
  have hregisters : LabelBoolGateRegisters Q i τ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [τ, θ, υ] using hcursor
    · simp [τ, θ, υ, g]
    · simp [τ, θ, υ, g]
    · simp [τ, θ, υ, g]
  have harras : LabelBoolGateArrays Q τ := by
    simpa [LabelBoolGateArrays, τ, θ, υ]
      using (show LabelBoolGateArrays Q σ
        from ⟨hk, ha0, ha1⟩)
  refine ⟨τ, ?_, hregisters,
    harras, ?_, ?_⟩
  · simpa [loadLabelBooleanGate] using
      rKind.seq (rArg0.seq rArg1)
  · rfl
  · rfl

end StrongSpernerLabelBoolGateLoadRAM
end FairDivision.FE.Hardness
