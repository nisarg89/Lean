import Lax808846Proofs.Bounds
import Lax808846Proofs.Reasoning

/-!
# Bounded IMP+ runs preserve bounded output streams

Each write in the published bounded semantics evaluates its expression
below the word base. This invariant supplies the output half of
`FitsInWords` from any counted Spec whose initial output is empty.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Every output word after a bounded command was either already in
the initial output or was emitted by a bounded write. -/
theorem sparseFE_bigStepB_outBounded
    {B : ℕ} {c : Com} {σ τ : Env} {k : ℕ}
    (h : BigStepB B c σ τ k)
    (hσ : ∀ u ∈ σ.out, u < B) :
    ∀ u ∈ τ.out, u < B := by
  induction h with
  | skip => exact hσ
  | assign _ => exact hσ
  | store _ _ _ => exact hσ
  | seq _ _ ih ih' => exact ih' (ih hσ)
  | ite_true _ _ ih => exact ih hσ
  | ite_false _ _ ih => exact ih hσ
  | while_true _ _ _ ih ih' => exact ih' (ih hσ)
  | while_false _ => exact hσ
  | read _ => exact hσ
  | write he =>
      intro u hu
      rcases List.mem_append.mp hu with hold | hnew
      · exact hσ u hold
      · simp only [List.mem_singleton] at hnew
        subst u
        exact Expr.lt_of_evalB he

/-- A counted run with empty initial output has every final output
word below its RAM base. -/
theorem sparseFE_run_output_bounded
    {B : ℕ} {c : Com} {σ τ : Env} {K : ℕ}
    (h : Run B c σ τ K)
    (hEmpty : σ.out = []) :
    ∀ u ∈ τ.out, u < B := by
  obtain ⟨_, _, hBig⟩ := h
  exact sparseFE_bigStepB_outBounded hBig
    (by simp [hEmpty])

end FairDivision.FE
