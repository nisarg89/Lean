import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Mathlib.Tactic

/-!
# Fixed leaf instructions for the Boolean nine-gate macro

One leaf sets all six output descriptor registers for either a NOT
gate or a NOR gate. The outer finite decision tree selects its source
wire roles from the parsed gate kind and one of nine slots.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockLeafRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- A wire whose numeric address has been prepared in a fixed RAM
register. The outer block pass computes these addresses arithmetically
or reads them from the earlier-result array. -/
inductive WireRole where
  | input | prev0 | prev1 | zero | one
  | out0 | out1 | out2 | out3 | out4
  | out5 | out6 | out7 | out8
  deriving DecidableEq

def WireRole.name : WireRole → String
  | .input => "block.input"
  | .prev0 => "block.prev0"
  | .prev1 => "block.prev1"
  | .zero => "block.zero"
  | .one => "block.one"
  | .out0 => "block.out0"
  | .out1 => "block.out1"
  | .out2 => "block.out2"
  | .out3 => "block.out3"
  | .out4 => "block.out4"
  | .out5 => "block.out5"
  | .out6 => "block.out6"
  | .out7 => "block.out7"
  | .out8 => "block.out8"

def WireRole.value (r : WireRole) (σ : Env) : ℕ :=
  σ.vars r.name

/-- Source role, final output address, and optional second NOR source
are already available as scalar registers. The six assignments are
fixed for each finite leaf. -/
def emitBoolBlockLeaf
    (nor : Bool) (u w : WireRole) : Com :=
  .seq (.assign "gate.bit0" (.lit 0))
    (.seq (.assign "gate.bit1"
      (.lit (if nor then 1 else 0)))
      (.seq (.assign "gate.arity"
        (.lit (if nor then 3 else 2)))
        (.seq (.assign "gate.u" (.var u.name))
          (.seq (.assign "gate.v"
              (if nor then .var w.name else .var "block.out"))
            (.assign "gate.w"
              (if nor then .var "block.out" else .lit 0))))))

theorem emitBoolBlockLeaf_run
    (B : ℕ) (hB : 3 < B)
    (nor : Bool) (u w : WireRole)
    (σ : Env)
    (hu : u.value σ < B)
    (hv : σ.vars "block.out" < B)
    (hw : w.value σ < B) :
    ∃ τ, Run B (emitBoolBlockLeaf nor u w)
        σ τ 12 ∧
      τ.vars "gate.bit0" = 0 ∧
      τ.vars "gate.bit1" =
        (if nor then 1 else 0) ∧
      τ.vars "gate.arity" =
        (if nor then 3 else 2) ∧
      τ.vars "gate.u" = u.value σ ∧
      τ.vars "gate.v" =
        (if nor then w.value σ else σ.vars "block.out") ∧
      τ.vars "gate.w" =
        (if nor then σ.vars "block.out" else 0) ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let σ0 := σ.setVar "gate.bit0" 0
  let σ1 := σ0.setVar "gate.bit1"
    (if nor then 1 else 0)
  let σ2 := σ1.setVar "gate.arity"
    (if nor then 3 else 2)
  let σ3 := σ2.setVar "gate.u" (u.value σ)
  let σ4 := σ3.setVar "gate.v"
    (if nor then w.value σ else σ.vars "block.out")
  let τ := σ4.setVar "gate.w"
    (if nor then σ.vars "block.out" else 0)
  have e0 : (Expr.lit 0).evalB B σ = some 0 :=
    evalB_lit (by omega)
  have e1 : (Expr.lit (if nor then 1 else 0)).evalB B σ0 =
        some (if nor then 1 else 0) :=
    evalB_lit (by cases nor <;> simp <;> omega)
  have e2 : (Expr.lit (if nor then 3 else 2)).evalB B σ1 =
        some (if nor then 3 else 2) :=
    evalB_lit (by cases nor <;> simp <;> omega)
  have eu : (Expr.var u.name).evalB B σ2 =
      some (u.value σ) := by
    have hval : σ2.vars u.name = u.value σ := by
      cases u <;>
        simp [σ2, σ1, σ0, WireRole.value,
          WireRole.name, Env.setVar]
    simpa [hval] using
      (evalB_var (B := B) (σ := σ2)
        (x := u.name)
        (by simpa [hval] using hu))
  have out3 : σ3.vars "block.out" = σ.vars "block.out" := by
    simp [σ3, σ2, σ1, σ0, Env.setVar]
  have out4 : σ4.vars "block.out" = σ.vars "block.out" := by
    simpa [σ4, Env.setVar] using out3
  have second3 : σ3.vars w.name = w.value σ := by
    cases w <;>
      simp [σ3, σ2, σ1, σ0, WireRole.value, WireRole.name, Env.setVar]
  have ev :
      (if nor then Expr.var w.name else Expr.var "block.out").evalB B σ3 =
        some (if nor then w.value σ else σ.vars "block.out") := by
    cases nor
    · simpa [out3] using
        (evalB_var (B := B) (σ := σ3) (x := "block.out") (by rwa [out3]))
    · simpa [second3] using
        (evalB_var (B := B) (σ := σ3) (x := w.name) (by rwa [second3]))
  have ew :
      (if nor then Expr.var "block.out" else Expr.lit 0).evalB B σ4 =
        some (if nor then σ.vars "block.out" else 0) := by
    cases nor
    · exact evalB_lit (by omega)
    · simpa [out4] using
        (evalB_var (B := B) (σ := σ4) (x := "block.out") (by rwa [out4]))
  have r0 : Run B
      (.assign "gate.bit0" (.lit 0)) σ σ0 2 := by
    simpa [σ0, Expr.size] using Run.assign e0
  have r1 : Run B
      (.assign "gate.bit1"
        (.lit (if nor then 1 else 0)))
      σ0 σ1 2 := by
    simpa [σ1, Expr.size] using Run.assign e1
  have r2 : Run B
      (.assign "gate.arity"
        (.lit (if nor then 3 else 2)))
      σ1 σ2 2 := by
    simpa [σ2, Expr.size] using Run.assign e2
  have r3 : Run B
      (.assign "gate.u" (.var u.name))
      σ2 σ3 2 := by
    simpa [σ3, Expr.size] using Run.assign eu
  have r4 : Run B
      (.assign "gate.v" (if nor then .var w.name else .var "block.out"))
      σ3 σ4 2 := by
    cases nor <;> simpa [σ4, Expr.size] using Run.assign ev
  have r5 : Run B
      (.assign "gate.w"
        (if nor then .var "block.out" else .lit 0))
      σ4 τ 2 := by
    cases nor <;> simpa [τ, Expr.size] using Run.assign ew
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [emitBoolBlockLeaf] using
      r0.seq (r1.seq (r2.seq
        (r3.seq (r4.seq r5))))
  · simp [τ, σ4, σ3, σ2, σ1, σ0]
  · simp [τ, σ4, σ3, σ2, σ1, σ0]
  · simp [τ, σ4, σ3, σ2, σ1, σ0]
  · simp [τ, σ4, σ3, σ2, σ1, σ0]
  · simp [τ, σ4, σ3, σ2, σ1, σ0]
  · simp [τ, σ4, σ3, σ2, σ1, σ0]
  · simp [τ, σ4, σ3, σ2, σ1, σ0]
  · simp [τ, σ4, σ3, σ2, σ1, σ0]
  · simp [τ, σ4, σ3, σ2, σ1, σ0]

end StrongSpernerBoolBlockLeafRAM
end FairDivision.FE.Hardness
