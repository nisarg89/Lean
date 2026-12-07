import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockOutRolesRAM
import Mathlib.Tactic

/-!
# Physical base address for one Boolean nine-wire macro

All nine output-role addresses share the base `baseWires + 9*g`.
This fixed arithmetic assignment reads only the numeric source gate
cursor and the base wire count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockBaseRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def prepareBoolBlockBase : Com :=
  .assign "block.base"
    (.add (.var "block.baseWires")
      (.mul (.lit 9) (.var "raw.gate.i")))

theorem prepareBoolBlockBase_spec
    (B base gate : ℕ)
    (hB : 9 < B)
    (hwhole : base + 9 * gate + 8 < B) :
    Spec B
      (fun σ =>
        σ.vars "block.baseWires" = base ∧
        σ.vars "raw.gate.i" = gate)
      prepareBoolBlockBase
      (fun σ τ =>
        τ.vars "block.base" = base + 9 * gate ∧
        τ.vars "block.baseWires" = base ∧
        τ.vars "raw.gate.i" = gate ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      6 := by
  intro σ ⟨hbase, hgate⟩
  have hbaseB : base < B := by omega
  have hgateB : gate < B := by omega
  have hmulB : 9 * gate < B := by omega
  have hsumB : base + 9 * gate < B := by omega
  have ebase :
      (Expr.var "block.baseWires").evalB B σ =
        some base := by
    simpa [hbase] using
      (evalB_var (B := B) (σ := σ)
        (x := "block.baseWires")
        (by simpa [hbase] using hbaseB))
  have enine : (Expr.lit 9).evalB B σ = some 9 :=
    evalB_lit hB
  have egate : (Expr.var "raw.gate.i").evalB B σ =
      some gate := by
    simpa [hgate] using
      (evalB_var (B := B) (σ := σ)
        (x := "raw.gate.i")
        (by simpa [hgate] using hgateB))
  have emul :
      (Expr.mul (.lit 9) (.var "raw.gate.i")).evalB B σ = some (9 * gate) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) enine egate
        (by simpa only [hgate, Bop.apply_mul]
          using hmulB))
  have eadd :
      (Expr.add (.var "block.baseWires")
        (.mul (.lit 9) (.var "raw.gate.i"))).evalB B σ = some (base + 9 * gate) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) ebase emul
        (by simpa only [hbase, hgate,
            Bop.apply_add] using hsumB))
  let τ := σ.setVar "block.base" (base + 9 * gate)
  have hr : Run B prepareBoolBlockBase σ τ 6 := by
    simpa [prepareBoolBlockBase,
      τ, Expr.size] using Run.assign eadd
  exact ⟨τ, hr,
    by simp [τ],
    by simpa [τ] using hbase,
    by simpa [τ] using hgate,
    by simp [τ], by simp [τ], by simp [τ]⟩

end StrongSpernerBoolBlockBaseRAM
end FairDivision.FE.Hardness
