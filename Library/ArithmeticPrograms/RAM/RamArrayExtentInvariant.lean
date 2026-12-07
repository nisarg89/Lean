import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# IMP+ executions preserve array extents

An IMP+ store replaces one list entry and never reallocates its array.
This small generic fact lets a repeated FE LP query reset the same
coefficient arrays after the previous query has overwritten them.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Every big step preserves the length of every allocated array. -/
theorem bigStep_array_length
    {c : Com} {σ τ : Env} {steps : ℕ}
    (h : BigStep c σ τ steps) (a : String) :
    (τ.arrs a).length = (σ.arrs a).length := by
  induction h generalizing a with
  | skip => rfl
  | assign _ => rfl
  | store _ _ _ =>
      simp only [Env.setArr]
      split <;> simp_all
  | seq _ _ ih₁ ih₂ =>
      exact (ih₂ a).trans (ih₁ a)
  | ite_true _ _ ih => exact ih a
  | ite_false _ _ ih => exact ih a
  | while_true _ _ _ ih₁ ih₂ =>
      exact (ih₂ a).trans (ih₁ a)
  | while_false _ => rfl
  | read _ => rfl
  | write _ => rfl

/-- The same extent invariant for the bounded, counted RAM judgment. -/
theorem run_array_length
    {B : ℕ} {c : Com} {σ τ : Env} {K : ℕ}
    (h : Run B c σ τ K) (a : String) :
    (τ.arrs a).length = (σ.arrs a).length := by
  obtain ⟨_, _, hBig⟩ := h.bigStep
  exact bigStep_array_length hBig a

end FairDivision.Optimization
