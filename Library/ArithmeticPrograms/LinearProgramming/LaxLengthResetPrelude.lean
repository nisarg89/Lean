import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Reusable length-word prelude for the pinned RAM-to-TM simulator

The simulator supplies `xs.length :: xs` while a domain-specific fixed
IMP+ program may expect just `xs`. This three-step command reads the
leading length and clears its temporary scalar, restoring literally the
zero-memory environment on `xs`. No state-equivalence principle is needed.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxLengthResetPrelude

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Uniform fixed IMP+ syntax independent of the physical input. -/
def lengthReset : Com :=
  .seq (.read "input.length")
    (.assign "input.length" (.lit 0))

/-- Exact transition from the simulator's framed input state to the
unframed zero-memory state, at three source instructions. -/
theorem lengthReset_run
    (B : ℕ) (ext : String → ℕ) (xs : List ℕ)
    (hB : 0 < B) :
    Run B lengthReset
      (initEnv ext (xs.length :: xs))
      (initEnv ext xs) 3 := by
  let σ := initEnv ext (xs.length :: xs)
  let ω : Env := {σ.setVar "input.length" xs.length with inp := xs}
  have hread : Run B (.read "input.length") σ ω 1 := by
    apply Run.read
    rfl
  let υ := ω.setVar "input.length" 0
  have hzero : Run B
      (.assign "input.length" (.lit 0)) ω υ 2 := by
    apply Run.assign
    exact evalB_lit hB
  have hreset : υ = initEnv ext xs := by
    apply Env.ext
    · funext name
      by_cases h : name = "input.length" <;>
        simp [υ, ω, σ, initEnv, Env.setVar, h]
    · rfl
    · rfl
    · rfl
  simpa [lengthReset, σ, hreset] using hread.seq hzero

end FairDivision.Optimization.LaxLengthResetPrelude
