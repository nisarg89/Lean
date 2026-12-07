import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPreliminaryConstantsRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseSeparateBankRAM
import Mathlib.Tactic

/-!
# Fixed scalar setup of the short free/PURIFY base bank

The paper copy-count program already computed `paper.nm` and `paper.q`.
Five fixed assignments put these values and their doubled offsets in
the registers read by the short base producer and copied-input-map
producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBaseScalarSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- A fixed producer for all base-bank and input-map setup scalars. -/
def setupBaseBankScalars : Com :=
  .seq (.assign "base.unary.count"
      (.var "paper.nm"))
    (.seq (.assign "base.stage.count"
        (.var "paper.q"))
      (.seq (.assign "base.wireStart"
          (.add (.lit 12)
            (.mul (.lit 2) (.var "paper.nm"))))
        (.seq (.assign "base.pairWidth"
            (.mul (.lit 2) (.var "paper.q")))
          (.assign "purify.q"
            (.var "paper.q")))))

theorem setupBaseBankScalars_spec
    (B N M q : ℕ)
    (hB : 12 < B)
    (hNM : N * M < B)
    (hq : q < B)
    (hDoubleNM : 2 * (N * M) < B)
    (hStart : 12 + 2 * (N * M) < B)
    (hDoubleQ : 2 * q < B) :
    Spec B
      (fun σ =>
        σ.vars "paper.nm" = N * M ∧
        σ.vars "paper.q" = q)
      setupBaseBankScalars
      (fun _ τ =>
        τ.vars "base.unary.count" = N * M ∧
        τ.vars "base.stage.count" = q ∧
        τ.vars "base.wireStart" =
          12 + 2 * (N * M) ∧
        τ.vars "base.pairWidth" = 2 * q ∧
        τ.vars "purify.q" = q)
      16 := by
  intro σ ⟨hNMσ, hqσ⟩
  dsimp [setupBaseBankScalars]
  run_vcg
  all_goals simp_all <;> omega

end StrongSpernerBaseScalarSetupRAM
end FairDivision.FE.Hardness
