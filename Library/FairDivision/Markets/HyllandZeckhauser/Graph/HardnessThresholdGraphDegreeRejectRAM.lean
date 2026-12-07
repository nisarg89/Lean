import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeGuardLoadRAM
import Mathlib.Tactic

/-!
# Fixed flag update used by the FE graph admissibility guard

A failed numeric comparison clears the validity flag. The command
never changes graph arrays, the current vertex, or either tape. This
small theorem is reused for each of the three degree comparisons.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphDegreeRejectRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Clear the flag precisely when the supplied fixed comparison holds. -/
def rejectOn (c : Cond) : Com :=
  .ite c (.assign "graph.admissible" (.lit 0)) .skip

theorem rejectOn_run
    (B : ℕ) (σ : Env) (c : Cond) (bad : Bool)
    (hB : 0 < B)
    (hc : c.evalB B σ = some bad) :
    ∃ τ, Run B (rejectOn c) σ τ (c.size + 4) ∧
      τ.vars "graph.admissible" =
        (if bad then 0 else σ.vars "graph.admissible") ∧
      (∀ x, x ≠ "graph.admissible" → τ.vars x = σ.vars x) ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  cases bad with
  | false =>
      refine ⟨σ, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · have hr := Run.ite_false
          (c := (.assign "graph.admissible" (.lit 0)))
          hc (Run.skip (B := B) (σ := σ))
        exact (show Run B (rejectOn c) σ σ
          (1 + c.size + 1) from
            (by simpa [rejectOn] using hr)).mono (by omega)
      · simp
      · intro _ _; rfl
  | true =>
      let τ := σ.setVar "graph.admissible" 0
      have hrAssign : Run B
          (.assign "graph.admissible" (.lit 0)) σ τ 2 := by
        simpa [τ, Expr.size] using
          (Run.assign (evalB_lit hB :
            (Expr.lit 0).evalB B σ = some 0))
      refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hr := Run.ite_true
          (d := (.skip : Com)) hc hrAssign
        exact (show Run B (rejectOn c) σ τ
          (1 + c.size + 2) from
            (by simpa [rejectOn] using hr)).mono (by omega)
      · simp [τ, Env.setVar]
      · intro x hx
        simp [τ, Env.setVar, hx]
      · simp [τ, Env.setVar]
      · simp [τ, Env.setVar]
      · simp [τ, Env.setVar]

end GraphDegreeRejectRAM
end FairDivision.FE.Hardness
