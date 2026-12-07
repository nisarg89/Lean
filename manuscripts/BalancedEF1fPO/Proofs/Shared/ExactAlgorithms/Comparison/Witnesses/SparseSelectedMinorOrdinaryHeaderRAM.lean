import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-! The unchanged ordinary two-word valuation header and its counted Spec.
No selected-minor family or perturbation theorem is needed to read it. -/

set_option autoImplicit false
namespace FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- A two-word physical header reader. The actual reference/radius
readers follow it without any special-purpose family data. -/
def sparseFEReadOrdinaryHeader : Com :=
  .seq (.read "family.m") (.read "coordinate.n")

theorem sparseFEReadOrdinaryHeader_spec
    (B m N : ℕ) (rest : List ℕ)
    (hmB : m < B) (hNB : N < B) :
    Spec B
      (fun σ => σ.inp = [m, N] ++ rest)
      sparseFEReadOrdinaryHeader
      (fun σ τ =>
        τ.vars "family.m" = m ∧
        τ.vars "coordinate.n" = N ∧
        τ.inp = rest ∧ τ.arrs = σ.arrs)
      2 := by
  intro σ hinp
  run_vcg
  all_goals
    simp_all [sparseFEReadOrdinaryHeader, Env.setVar]

end FairDivision.FE
