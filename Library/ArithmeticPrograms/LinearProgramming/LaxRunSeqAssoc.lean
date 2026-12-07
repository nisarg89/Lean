import Lax808846Proofs.Reasoning

/-!
# Reassociate costed IMP+ sequencing without changing execution

Several imported readers group their commands differently from a composed
FE parser. The bounded big-step semantics has additive sequence costs, so
both groupings have the same final environment and cost bound. This is a
small, general bridge; no command or proof is duplicated.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxRunSeqAssoc

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

theorem left_to_right {B K : ℕ}
    {c d e : Com} {σ τ : Env}
    (h : Run B (.seq (.seq c d) e) σ τ K) :
    Run B (.seq c (.seq d e)) σ τ K := by
  obtain ⟨k, hk, hstep⟩ := h
  cases hstep with
  | seq hcd he =>
      cases hcd with
      | seq hc hd =>
          have hNew := BigStepB.seq hc (BigStepB.seq hd he)
          exact ⟨_, by simpa only [Nat.add_assoc] using hk, hNew⟩

theorem right_to_left {B K : ℕ}
    {c d e : Com} {σ τ : Env}
    (h : Run B (.seq c (.seq d e)) σ τ K) :
    Run B (.seq (.seq c d) e) σ τ K := by
  obtain ⟨k, hk, hstep⟩ := h
  cases hstep with
  | seq hc hde =>
      cases hde with
      | seq hd he =>
          have hNew := BigStepB.seq (BigStepB.seq hc hd) he
          exact ⟨_, by simpa only [Nat.add_assoc] using hk, hNew⟩

end FairDivision.Optimization.LaxRunSeqAssoc
