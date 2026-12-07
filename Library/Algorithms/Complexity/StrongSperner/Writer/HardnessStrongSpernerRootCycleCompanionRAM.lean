import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerRootCyclePairRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Companion-wire address for the free-root cycle

The root-cycle low wire is `12+2u`; the fixed RAM assignment writes
its adjacent high wire into the companion register.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRootCycleCompanionRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def prepareRootCycleCompanion : Com :=
  .assign "base.companion"
    (.add (.var "base.root") (.lit 1))

theorem prepareRootCycleCompanion_spec
    (B u : ℕ) (hB : 1 < B)
    (hlow : 12 + 2 * u < B)
    (hhigh : 12 + 2 * u + 1 < B) :
    Spec B
      (fun σ => σ.vars "base.root" =
        12 + 2 * u)
      prepareRootCycleCompanion
      (fun σ τ =>
        τ.vars "base.root" = 12 + 2 * u ∧
        τ.vars "base.companion" =
          12 + 2 * u + 1 ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      4 := by
  intro σ hroot
  have eroot :
      (Expr.var "base.root").evalB B σ =
        some (12 + 2 * u) := by
    simpa [hroot] using
      (evalB_var (B := B) (σ := σ)
        (x := "base.root")
        (by simpa [hroot] using hlow))
  have eone : (Expr.lit 1).evalB B σ =
      some 1 := evalB_lit hB
  have ehigh :
      (Expr.add (.var "base.root") (.lit 1)).evalB B σ =
        some (12 + 2 * u + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eroot eone
        (by simpa only [hroot, Bop.apply_add]
          using hhigh))
  let τ := σ.setVar "base.companion"
    (12 + 2 * u + 1)
  have hr : Run B prepareRootCycleCompanion
      σ τ 4 := by
    simpa [prepareRootCycleCompanion,
      τ, Expr.size] using Run.assign ehigh
  exact ⟨τ, hr,
    by simp [τ, hroot],
    by simp [τ],
    by simp [τ],
    by simp [τ],
    by simp [τ]⟩

end StrongSpernerRootCycleCompanionRAM
end FairDivision.FE.Hardness
