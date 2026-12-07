import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPClassifierSpec
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Compute common-gain LP dimensions from the buyer count

Every loop bound and bank extent is computed by fixed natural-word
arithmetic from `fe.a`.  The finite row and variable counts agree with
the structured rational program used by the exact LP solver.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- No size-dependent code is embedded in the program. -/
def prepareCommonDimensionsRAM : Com :=
  .seq (.assign "fe.n" (.var "fe.a"))
    (.seq (.assign "fe.m" (.var "fe.a"))
      (.seq (.assign "fe.a2" (.mul (.var "fe.a") (.var "fe.a")))
        (.seq (.assign "fe.twoa" (.mul (.lit 2) (.var "fe.a")))
          (.seq (.assign "fe.rows" (.mul (.lit 3) (.var "fe.a")))
            (.seq (.assign "fe.split" (.add (.var "fe.a2") (.lit 2)))
              (.seq (.assign "build.count"
                (.add (.add (.mul (.var "fe.rows") (.var "fe.split"))
                  (.var "fe.rows")) (.var "fe.split")))
                (.assign "fe.bank.length"
                  (.add (.var "fe.a2") (.var "fe.a")))))))))

/-- All computed loop dimensions are exactly the typed LP dimensions. -/
theorem prepareCommonDimensionsRAM_spec
    (A B : ℕ) (hWidth : CommonClassifierWidth A B) :
    Spec B (fun σ => σ.vars "fe.a" = A)
      prepareCommonDimensionsRAM
      (fun _ τ => τ.vars "fe.n" = A ∧
        τ.vars "fe.m" = A ∧
        τ.vars "fe.a" = A ∧
        τ.vars "fe.a2" = A * A ∧
        τ.vars "fe.twoa" = 2 * A ∧
        τ.vars "fe.rows" = Fintype.card (CommonLPRow A) ∧
        τ.vars "fe.split" = Fintype.card (CommonLPVar A) ∧
        τ.vars "build.count" = entryCount A ∧
        τ.vars "fe.bank.length" = A * A + A)
      32 := by
  have hCount : entryCount A =
      (3 * A) * (A * A + 2) + 3 * A + (A * A + 2) := by
    simp [entryCount, row_card, var_card] <;> ring
  intro σ hA
  run_vcg
  all_goals simp_all [prepareCommonDimensionsRAM,
    row_card, var_card, hCount,
    Bop.apply_add, Bop.apply_mul]
  all_goals nlinarith [hWidth.bound]

end RationalCommonLP
end FairDivision.FE.Hardness
