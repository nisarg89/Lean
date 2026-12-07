import ArithmeticPrograms.LinearProgramming.LaxGuardedOptimalTagReaderTotal
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Rejection of a nonzero LP-certificate tag

The generic rejection Spec is moved once from
`FE.FixedAgentParetoNonoptimalReplyRAM`, preserving its full declaration
name, command and bound. Comparison-region readers can use it without
importing the separate Pareto LP and its optimal-reply theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.Optimization.LaxGuardedOptimalTagReader

/-- On any nonzero tag, the fixed guarded reader rejects the payload
without reading a rational vector. -/
theorem rationalPareto_guarded_nonzero_tag_spec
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
      (guardedOptimalTagAndVector source)
      (fun σ τ =>
        τ.vars "input.valid" = 0 ∧ τ.out = σ.out)
      ((36 * M.size + 82) * N + 40) := by
  intro σ ⟨hinp, hremaining, hvalid, hbounded⟩
  obtain ⟨υ, hrTag, hreadTag, _, _, hvalidυ⟩ :=
    (Lax109476Proofs.RamInput.safeRead_spec
      B "certificate.tag" (tag :: rest) 1
      (by omega) hInput (by omega)
      (by decide) (by decide))
      σ ⟨hinp, hremaining, hvalid, hbounded⟩
  have hread : υ.vars "certificate.tag" = tag := by
    simpa using hreadTag
  have hcond :
      (Cond.eq (.var "certificate.tag") (.lit 0)).evalB B υ =
        some false := by
    simpa [hread, htag] using evalB_condEq
      (evalB_var (B := B) (σ := υ)
        (x := "certificate.tag") (by rw [hread]; omega))
      (evalB_lit (by omega : 0 < B))
  let τ := υ.setVar "input.valid" 0
  have hReject : Run B
      (.assign "input.valid" (.lit 0)) υ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign (evalB_lit (B := B) (σ := υ)
        (by omega : 0 < B)))
  have hRun := hrTag.seq
    (Run.ite_false (c := Lax109476Proofs.RamReadArray.readLoop source) hcond hReject)
  refine ⟨τ, ?_, by simp [τ], ?_⟩
  · simpa [guardedOptimalTagAndVector] using
      hRun.mono (by simp only [Cond.size, Expr.size]; omega)
  · exact hRun.out_eq (by
      change (guardedOptimalTagAndVector "").NoWrite
      decide)

end FairDivision.FE
