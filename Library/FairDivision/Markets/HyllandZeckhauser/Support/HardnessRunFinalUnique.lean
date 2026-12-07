import Lax808846Proofs.Reasoning

/-!
# Final-state uniqueness for cost-bounded IMP+ runs

Two valid executions of the same fixed command on the same initial
environment reach the same final environment, even when their
accounting allowances differ. This is immediate from the pinned
unbounded big-step uniqueness theorem. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RunFinalUnique

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Cost slack does not change the deterministic final state. -/
theorem Run.final_unique
    {B : ℕ} {c : Com}
    {σ τ₁ τ₂ : Env}
    {K₁ K₂ : ℕ}
    (h₁ : Run B c σ τ₁ K₁)
    (h₂ : Run B c σ τ₂ K₂) :
    τ₁ = τ₂ := by
  obtain ⟨k₁, _, hb₁⟩ := h₁
  obtain ⟨k₂, _, hb₂⟩ := h₂
  exact (BigStep.unique
    hb₁.bigStep hb₂.bigStep).1

end RunFinalUnique
end FairDivision.FE.Hardness
