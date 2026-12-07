import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerFreePurifyNumericDescriptors
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed root-cycle NOT descriptor registers

Each unary input starts with a two-NOT free-root cycle. The two
compile-time specializations of this command reverse its low and high
wire roles.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRootCycleRegistersRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerFreePurifyNumericDescriptors

/-- `false` writes the low-output gate; `true` writes its companion. -/
def prepareRootCycleRegisters (side : Bool) : Com :=
  .seq (.assign "gate.bit0" (.lit 0))
    (.seq (.assign "gate.bit1" (.lit 0))
      (.seq (.assign "gate.arity" (.lit 2))
        (.seq (.assign "gate.u"
          (if side then .var "base.root"
            else .var "base.companion"))
          (.seq (.assign "gate.v"
            (if side then .var "base.companion"
              else .var "base.root"))
            (.assign "gate.w" (.lit 0))))))

theorem prepareRootCycleRegisters_run
    (B low high : ℕ) (side : Bool)
    (hB : 3 < B) (hlow : low < B)
    (hhigh : high < B)
    (σ : Env)
    (hlowσ : σ.vars "base.root" = low)
    (hhighσ : σ.vars "base.companion" = high) :
    ∃ τ, Run B (prepareRootCycleRegisters side)
        σ τ 12 ∧
      τ.vars "gate.bit0" = 0 ∧
      τ.vars "gate.bit1" = 0 ∧
      τ.vars "gate.arity" = 2 ∧
      τ.vars "gate.u" =
        (if side then low else high) ∧
      τ.vars "gate.v" =
        (if side then high else low) ∧
      τ.vars "gate.w" = 0 ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let σ0 := σ.setVar "gate.bit0" 0
  let σ1 := σ0.setVar "gate.bit1" 0
  let σ2 := σ1.setVar "gate.arity" 2
  let σ3 := σ2.setVar "gate.u"
    (if side then low else high)
  let σ4 := σ3.setVar "gate.v"
    (if side then high else low)
  let τ := σ4.setVar "gate.w" 0
  have e0 : (Expr.lit 0).evalB B σ =
      some 0 := evalB_lit (by omega)
  have e0' : (Expr.lit 0).evalB B σ0 =
      some 0 := evalB_lit (by omega)
  have e2 : (Expr.lit 2).evalB B σ1 =
      some 2 := evalB_lit (by omega)
  have eu :
      (if side then Expr.var "base.root"
        else Expr.var "base.companion").evalB B σ2 =
          some (if side then low else high) := by
    cases side with
    | false =>
        have hval : σ2.vars "base.companion" =
            high := by
          simp [σ2, σ1, σ0, hhighσ]
        simpa [hval] using
          (evalB_var (B := B) (σ := σ2)
            (x := "base.companion")
            (by simpa [hval] using hhigh))
    | true =>
        have hval : σ2.vars "base.root" =
            low := by
          simp [σ2, σ1, σ0, hlowσ]
        simpa [hval] using
          (evalB_var (B := B) (σ := σ2)
            (x := "base.root")
            (by simpa [hval] using hlow))
  have ev :
      (if side then Expr.var "base.companion"
        else Expr.var "base.root").evalB B σ3 =
          some (if side then high else low) := by
    cases side with
    | false =>
        have hval : σ3.vars "base.root" =
            low := by
          simp [σ3, σ2, σ1, σ0, hlowσ]
        simpa [hval] using
          (evalB_var (B := B) (σ := σ3)
            (x := "base.root")
            (by simpa [hval] using hlow))
    | true =>
        have hval : σ3.vars "base.companion" =
            high := by
          simp [σ3, σ2, σ1, σ0, hhighσ]
        simpa [hval] using
          (evalB_var (B := B) (σ := σ3)
            (x := "base.companion")
            (by simpa [hval] using hhigh))
  have e0'' : (Expr.lit 0).evalB B σ4 =
      some 0 := evalB_lit (by omega)
  have r0 : Run B
      (.assign "gate.bit0" (.lit 0))
      σ σ0 2 := by
    simpa [σ0, Expr.size] using Run.assign e0
  have r1 : Run B
      (.assign "gate.bit1" (.lit 0))
      σ0 σ1 2 := by
    simpa [σ1, Expr.size] using Run.assign e0'
  have r2 : Run B
      (.assign "gate.arity" (.lit 2))
      σ1 σ2 2 := by
    simpa [σ2, Expr.size] using Run.assign e2
  have r3 : Run B
      (.assign "gate.u"
        (if side then .var "base.root"
          else .var "base.companion"))
      σ2 σ3 2 := by
    cases side <;> simpa [σ3, Expr.size] using Run.assign (x := "gate.u") eu
  have r4 : Run B
      (.assign "gate.v"
        (if side then .var "base.companion"
          else .var "base.root"))
      σ3 σ4 2 := by
    cases side <;> simpa [σ4, Expr.size] using Run.assign (x := "gate.v") ev
  have r5 : Run B
      (.assign "gate.w" (.lit 0))
      σ4 τ 2 := by
    simpa [τ, Expr.size] using Run.assign e0''
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simpa [prepareRootCycleRegisters] using
      r0.seq (r1.seq (r2.seq
        (r3.seq (r4.seq r5))))
  all_goals simp [τ, σ4, σ3, σ2, σ1, σ0]

/-- A single finite case split relates the fixed root-cycle
registers to the exact typed gate in the paper base. -/
theorem rootCycleFields
    {N M q : ℕ} (i : Fin N × Fin M)
    (side : Bool) :
    let G := freePurifyCircuit N M q
    let j := purifyChainGateCode
      (11 + (N * M) * 2) N M q
      (.inl (freeRootGateCode N M
        (.inr (i, side))))
    StrongSpernerGateDescriptorRAM.tag0 (G.gate j) = 0 ∧
      StrongSpernerGateDescriptorRAM.tag1 (G.gate j) = 0 ∧
      StrongSpernerGateDescriptorRAM.arity (G.gate j) = 2 ∧
      StrongSpernerGateDescriptorRAM.firstAddress
        (G.gate j) =
          (if side then
            12 + 2 * (finProdFinEquiv i).val
           else 12 + 2 * (finProdFinEquiv i).val + 1) ∧
      StrongSpernerGateDescriptorRAM.secondAddress
        (G.gate j) =
          (if side then
            12 + 2 * (finProdFinEquiv i).val + 1
           else 12 + 2 * (finProdFinEquiv i).val) ∧
      StrongSpernerGateDescriptorRAM.thirdAddress
        (G.gate j) = 0 := by
  cases side with
  | false =>
      simpa using freePurify_root_first_fields i
  | true =>
      simpa using freePurify_root_second_fields i

end StrongSpernerRootCycleRegistersRAM
end FairDivision.FE.Hardness
