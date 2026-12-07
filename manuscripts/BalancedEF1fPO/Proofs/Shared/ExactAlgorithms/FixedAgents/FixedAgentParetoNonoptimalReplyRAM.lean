import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoOptimalReplyRAM
import ArithmeticPrograms.LinearProgramming.LaxGuardedNonzeroTagReader
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Nonoptimal Lax reply tags emit a false Pareto bit

The solver's infeasible certificate begins with tag one; the boxed
Pareto program excludes the unbounded tag two mathematically. The
fixed parser treats either nonzero tag uniformly, marks the payload
invalid, and emits zero. No certificate payload is trusted or read
on that branch.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.Optimization.LaxGuardedOptimalTagReader

/-- The full parser's nonoptimal branch emits the false Boolean word
within the same fixed polynomial vector-read budget. -/
theorem rationalParetoOptimalReplyCommand_nonoptimal_spec
    (B M N : ℕ) (source : String)
    (tag : ℕ) (rest : List ℕ)
    (hB : 2 < B) (hM : M < B)
    (htag : tag ≠ 0)
    (hTagM : tag ≤ M)
    (hInput : (tag :: rest).length < B)
    (hWords : ∀ z ∈ tag :: rest, z ≤ M) :
    Spec B
      (fun σ =>
        σ.inp = tag :: rest ∧
        σ.vars "input.remaining" = (tag :: rest).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (rationalParetoOptimalReplyCommand source)
      (fun σ τ => τ.out = σ.out ++ [0])
      (((36 * M.size + 82) * N + 40) + 6) := by
  intro σ hσ
  obtain ⟨υ, hrGuard, hInvalid, hOut⟩ :=
    (rationalPareto_guarded_nonzero_tag_spec
      B M N source tag rest hB hM htag
      hTagM hInput hWords) σ hσ
  have hb :
      (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
        some false := by
    simpa [hInvalid] using evalB_condEq
      (evalB_var (B := B) (σ := υ)
        (x := "input.valid") (by rw [hInvalid]; omega))
      (evalB_lit (by omega : 1 < B))
  let τ : Env := {υ with out := υ.out ++ [0]}
  have hWrite : Run B (.write (.lit 0)) υ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.write (evalB_lit (B := B) (σ := υ)
        (by omega : 0 < B)))
  have hRun := hrGuard.seq
    (Run.ite_false
      (c := rationalParetoReadMarginPositive source)
      hb hWrite)
  refine ⟨τ, ?_, ?_⟩
  · simpa [rationalParetoOptimalReplyCommand] using
      hRun.mono (by simp only [Cond.size, Expr.size]; omega)
  · simp [τ, hOut]

end FairDivision.FE
