import Lax808846Proofs.Spec

/-!
# Exact physical length-prefix restoration

The command and its counted restoration proof are moved unchanged from
`SparseSelectedMinorPhysicalInput`, which imports this module. Generic
preprocessors can reuse this literal three-instruction prefix without
importing the selected-minor program executed after it.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Consume the physical length prefix and restore the initially zero
scalar environment. -/
def sparseReadPhysicalLength : Com :=
  .seq (.read "physical.length")
    (.assign "physical.length" (.lit 0))

theorem sparseReadPhysicalLength_spec
    (B : ℕ) (ext : String → ℕ) (x : List ℕ)
    (hB : 0 < B) :
    Spec B
      (fun σ => σ = initEnv ext (x.length :: x))
      sparseReadPhysicalLength
      (fun _ τ => τ = initEnv ext x)
      3 := by
  intro σ hσ
  subst σ
  let υ : Env :=
    {(initEnv ext (x.length :: x)).setVar
      "physical.length" x.length with inp := x}
  have hrRead : Run B (.read "physical.length")
      (initEnv ext (x.length :: x)) υ 1 := by
    exact Run.read rfl
  have hrReset : Run B
      (.assign "physical.length" (.lit 0))
      υ (υ.setVar "physical.length" 0) 2 := by
    simpa [Expr.size] using
      (Run.assign (evalB_lit (B := B) (σ := υ) hB))
  have hrestored : υ.setVar "physical.length" 0 =
      initEnv ext x := by
    apply Env.ext
    · funext y
      by_cases hy : y = "physical.length" <;>
        simp [υ, Env.setVar, initEnv, hy]
    · rfl
    · rfl
    · rfl
  refine ⟨υ.setVar "physical.length" 0, ?_, hrestored⟩
  simpa [sparseReadPhysicalLength] using
    (Run.seq hrRead hrReset)

end FairDivision.FE
