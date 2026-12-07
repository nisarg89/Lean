import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyStageAddressRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed six-field PURIFY descriptor register preparation

The address pass has selected the three actual chain wires. This
command writes the literal PURIFY tag and copies those addresses into
the six field registers consumed by the common descriptor store.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyDescriptorRegistersRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def preparePurifyDescriptorRegisters : Com :=
  .seq (.assign "gate.bit0" (.lit 1))
    (.seq (.assign "gate.bit1" (.lit 0))
      (.seq (.assign "gate.arity" (.lit 3))
        (.seq (.assign "gate.v" (.var "base.leaf"))
          (.assign "gate.w" (.var "base.next")))))

theorem preparePurifyDescriptorRegisters_spec
    (B u leaf next : ℕ)
    (hB : 3 < B)
    (hu : u < B) (hleaf : leaf < B)
    (hnext : next < B) :
    Spec B
      (fun σ =>
        σ.vars "gate.u" = u ∧
        σ.vars "base.leaf" = leaf ∧
        σ.vars "base.next" = next)
      preparePurifyDescriptorRegisters
      (fun σ τ =>
        τ.vars "gate.bit0" = 1 ∧
        τ.vars "gate.bit1" = 0 ∧
        τ.vars "gate.arity" = 3 ∧
        τ.vars "gate.u" = u ∧
        τ.vars "gate.v" = leaf ∧
        τ.vars "gate.w" = next ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      10 := by
  intro σ ⟨huσ, hleafσ, hnextσ⟩
  let σ0 := σ.setVar "gate.bit0" 1
  let σ1 := σ0.setVar "gate.bit1" 0
  let σ2 := σ1.setVar "gate.arity" 3
  let σ3 := σ2.setVar "gate.v" leaf
  let τ := σ3.setVar "gate.w" next
  have e1 : (Expr.lit 1).evalB B σ =
      some 1 := evalB_lit (by omega)
  have e0 : (Expr.lit 0).evalB B σ0 =
      some 0 := evalB_lit (by omega)
  have e3 : (Expr.lit 3).evalB B σ1 =
      some 3 := evalB_lit (by omega)
  have ev : (Expr.var "base.leaf").evalB B σ2 =
      some leaf := by
    have hval : σ2.vars "base.leaf" = leaf := by
      simp [σ2, σ1, σ0, hleafσ]
    simpa [hval] using
      (evalB_var (B := B) (σ := σ2)
        (x := "base.leaf")
        (by simpa [hval] using hleaf))
  have ew : (Expr.var "base.next").evalB B σ3 =
      some next := by
    have hval : σ3.vars "base.next" = next := by
      simp [σ3, σ2, σ1, σ0, hnextσ]
    simpa [hval] using
      (evalB_var (B := B) (σ := σ3)
        (x := "base.next")
        (by simpa [hval] using hnext))
  have r0 : Run B
      (.assign "gate.bit0" (.lit 1)) σ σ0 2 := by
    simpa [σ0, Expr.size] using Run.assign e1
  have r1 : Run B
      (.assign "gate.bit1" (.lit 0)) σ0 σ1 2 := by
    simpa [σ1, Expr.size] using Run.assign e0
  have r2 : Run B
      (.assign "gate.arity" (.lit 3)) σ1 σ2 2 := by
    simpa [σ2, Expr.size] using Run.assign e3
  have r3 : Run B
      (.assign "gate.v" (.var "base.leaf"))
      σ2 σ3 2 := by
    simpa [σ3, Expr.size] using Run.assign ev
  have r4 : Run B
      (.assign "gate.w" (.var "base.next"))
      σ3 τ 2 := by
    simpa [τ, Expr.size] using Run.assign ew
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [preparePurifyDescriptorRegisters] using
      r0.seq (r1.seq (r2.seq (r3.seq r4)))
  all_goals simp [τ, σ3, σ2, σ1, σ0, huσ,
    hleafσ, hnextσ]

end StrongSpernerPurifyDescriptorRegistersRAM
end FairDivision.FE.Hardness
