import Lax808846Proofs.Frame

/-!
# Output-word bounds from the actual bounded imperative run

Every write in the bounded semantics evaluates below the chosen RAM
base. Thus a fresh bounded run supplies the output-word fit needed by
the existing RAM-to-TM transport directly, including arithmetic words
newly computed by the program.


-/

set_option autoImplicit false

namespace FairDivision.FE.FixedAgentOutputWordBound

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

theorem bigStepB_output_bounded
    {B : ℕ} {c : Com} {σ τ : Env} {k : ℕ}
    (h : BigStepB B c σ τ k) (hInitial : ∀ u ∈ σ.out, u < B) :
    ∀ u ∈ τ.out, u < B := by
  induction h with
  | skip => exact hInitial
  | assign h => exact hInitial
  | store hi he hk => exact hInitial
  | seq hc hd ihc ihd => exact ihd (ihc hInitial)
  | ite_true hb hc ih => exact ih hInitial
  | ite_false hb hd ih => exact ih hInitial
  | while_true hb hc hw ihc ihw => exact ihw (ihc hInitial)
  | while_false hb => exact hInitial
  | read h => exact hInitial
  | write h =>
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hInitial u hu
    · simp only [List.mem_singleton] at hu
      subst u
      exact Expr.lt_of_evalB h

theorem output_bounded
    {B : ℕ} {c : Com} {σ τ : Env} {K : ℕ}
    (h : Run B c σ τ K) (hInitial : ∀ u ∈ σ.out, u < B) :
    ∀ u ∈ τ.out, u < B := by
  obtain ⟨k, _, hStep⟩ := h
  exact bigStepB_output_bounded hStep hInitial

end FairDivision.FE.FixedAgentOutputWordBound
