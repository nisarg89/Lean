import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaReciprocal
import Lax109476Proofs.RamNaturalPower

/-!
# Integer-only producer of the FE perturbation denominator

For a fixed agent count `n`, this one IMP+ program reads item count
and the already scanned integer value bound from registers. It uses
the counted factorial and power loops and stores the exact denominator
of the manuscript's rational radius. All variable-sized loops read
live registers. The arithmetic word-fit conditions are stated as
concrete bounded-expression evaluations, to be discharged from the
explicit denominator bit bound before Turing transport.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Base of the `(n+1)`-st power in the Gram denominator. -/
def fixedAgentEtaPowerBase (n m V : ℕ) : ℕ :=
  (n + 1) * (2 * (m * V) + 1) ^ 2 + 1

/-- The Gram denominator splits into factorial times a power. -/
theorem fixedAgentGramD_factor_power (n m V : ℕ) :
    fixedAgentGramD n m V =
      (n + 1).factorial *
        (fixedAgentEtaPowerBase n m V) ^ (n + 1) := by
  rfl

/-- Evaluate the natural power base from `family.m` and `value.max`. -/
def fixedAgentEtaBaseExpr (n : ℕ) : Expr :=
  let z : Expr :=
    .add (.mul (.lit 2)
      (.mul (.var "family.m") (.var "value.max")))
      (.lit 1)
  .add (.mul (.lit (n + 1)) (.mul z z)) (.lit 1)

/-- Evaluate the cleared quarter factor `4A+5`. -/
def fixedAgentEtaRhoFactorExpr (n : ℕ) : Expr :=
  .add
    (.mul (.lit 4)
      (.mul
        (.mul
          (.mul (.add (.mul (.lit 2) (.lit n)) (.lit 4))
            (.lit n))
          (.var "family.m"))
        (.add (.var "value.max") (.lit 1))))
    (.lit 5)

/-- Multiply the positive factors of the canonical eta denominator. -/
def fixedAgentEtaDenominatorExpr (n : ℕ) : Expr :=
  .mul
    (.mul
      (.mul
        (.mul (.lit 32) (.lit n))
        (.var "eta.rhoFactor"))
      (.add (.var "family.m") (.lit 1)))
    (.var "gram.value")

/-- A fixed-n program with two live bounded loops. -/
def fixedAgentEtaDenominatorProgram (n : ℕ) : Com :=
  .seq (.assign "factorial.n" (.lit (n + 1)))
    (.seq Lax109476Proofs.RamNaturalPower.factorial
      (.seq (.assign "power.base" (fixedAgentEtaBaseExpr n))
        (.seq (.assign "power.exponent" (.lit (n + 1)))
          (.seq Lax109476Proofs.RamNaturalPower.power
            (.seq (.assign "gram.value"
                (.mul (.var "factorial.value")
                  (.var "power.value")))
              (.seq (.assign "eta.rhoFactor"
                  (fixedAgentEtaRhoFactorExpr n))
                (.assign "eta.denominator"
                  (fixedAgentEtaDenominatorExpr n))))))))

/-- The intended exact, counted producer contract. The four evaluation
hypotheses name the bounded natural operations that the surrounding
word-width polynomial must justify. They are semantic arithmetic
conditions on explicit expressions, never result oracles. -/
theorem fixedAgentEtaDenominatorProgram_spec
    (B n m V : ℕ)
    (hOne : 1 < B) (hLimit : n + 1 < B)
    (hFact : (n + 1).factorial < B)
    (hBaseOne : 1 ≤ fixedAgentEtaPowerBase n m V)
    (hBase : fixedAgentEtaPowerBase n m V < B)
    (hPower : fixedAgentEtaPowerBase n m V ^ (n + 1) < B)
    (hBaseEval : ∀ σ,
      σ.vars "family.m" = m → σ.vars "value.max" = V →
      (fixedAgentEtaBaseExpr n).evalB B σ =
        some (fixedAgentEtaPowerBase n m V))
    (hGramEval : ∀ σ,
      σ.vars "factorial.value" = (n + 1).factorial →
      σ.vars "power.value" =
        fixedAgentEtaPowerBase n m V ^ (n + 1) →
      (Expr.mul (.var "factorial.value")
        (.var "power.value")).evalB B σ =
        some (fixedAgentGramD n m V))
    (hRhoEval : ∀ σ,
      σ.vars "family.m" = m → σ.vars "value.max" = V →
      (fixedAgentEtaRhoFactorExpr n).evalB B σ =
        some (fixedAgentEtaRhoFactor n m V))
    (hDenEval : ∀ σ,
      σ.vars "family.m" = m →
      σ.vars "eta.rhoFactor" =
        fixedAgentEtaRhoFactor n m V →
      σ.vars "gram.value" = fixedAgentGramD n m V →
      (fixedAgentEtaDenominatorExpr n).evalB B σ =
        some (fixedAgentEtaDenominator n m V)) :
    Spec B
      (fun σ => σ.vars "family.m" = m ∧
        σ.vars "value.max" = V)
      (fixedAgentEtaDenominatorProgram n)
      (fun _ τ =>
        τ.vars "eta.denominator" =
          fixedAgentEtaDenominator n m V ∧
        τ.vars "family.m" = m ∧
        τ.vars "value.max" = V)
      (24 * (n + 1) + 200) := by
  have hFactorial := Lax109476Proofs.RamNaturalPower.factorial_spec
    B (n + 1) hLimit hFact
  have hPowerLoop := Lax109476Proofs.RamNaturalPower.power_spec
    B (fixedAgentEtaPowerBase n m V) (n + 1)
    hBaseOne hBase hLimit hPower
  rintro σ ⟨hm, hV⟩
  let σ₁ := σ.setVar "factorial.n" (n + 1)
  have hInit : Run B (.assign "factorial.n" (.lit (n + 1))) σ σ₁ 2 :=
    Run.assign (evalB_lit hLimit)
  obtain ⟨σ₂, hFactRun, hFactValue, _⟩ := hFactorial σ₁ (by
    simp [σ₁, Env.setVar])
  have hm₂ : σ₂.vars "family.m" = m := by
    rw [hFactRun.frame_var "family.m" (by decide)]
    simpa [σ₁, Env.setVar] using hm
  have hV₂ : σ₂.vars "value.max" = V := by
    rw [hFactRun.frame_var "value.max" (by decide)]
    simpa [σ₁, Env.setVar] using hV
  let σ₃ := σ₂.setVar "power.base" (fixedAgentEtaPowerBase n m V)
  have hBaseRun : Run B (.assign "power.base" (fixedAgentEtaBaseExpr n)) σ₂ σ₃ 20 :=
    Run.assign (hBaseEval σ₂ hm₂ hV₂)
  let σ₄ := σ₃.setVar "power.exponent" (n + 1)
  have hExponentRun : Run B (.assign "power.exponent" (.lit (n + 1))) σ₃ σ₄ 2 :=
    Run.assign (evalB_lit hLimit)
  obtain ⟨σ₅, hPowerRun, hPowerValue, _⟩ := hPowerLoop σ₄ (by
    simp [σ₄, σ₃, Env.setVar])
  have hFact₅ : σ₅.vars "factorial.value" = (n + 1).factorial := by
    rw [hPowerRun.frame_var "factorial.value" (by decide)]
    simpa [σ₄, σ₃, Env.setVar] using hFactValue
  have hm₅ : σ₅.vars "family.m" = m := by
    rw [hPowerRun.frame_var "family.m" (by decide)]
    simpa [σ₄, σ₃, Env.setVar] using hm₂
  have hV₅ : σ₅.vars "value.max" = V := by
    rw [hPowerRun.frame_var "value.max" (by decide)]
    simpa [σ₄, σ₃, Env.setVar] using hV₂
  let σ₆ := σ₅.setVar "gram.value" (fixedAgentGramD n m V)
  have hGramRun : Run B
      (.assign "gram.value" (.mul (.var "factorial.value") (.var "power.value")))
      σ₅ σ₆ 4 :=
    Run.assign (hGramEval σ₅ hFact₅ hPowerValue)
  let σ₇ := σ₆.setVar "eta.rhoFactor" (fixedAgentEtaRhoFactor n m V)
  have hRhoRun : Run B (.assign "eta.rhoFactor" (fixedAgentEtaRhoFactorExpr n))
      σ₆ σ₇ 18 :=
    Run.assign (hRhoEval σ₆
      (by simpa [σ₆, Env.setVar] using hm₅)
      (by simpa [σ₆, Env.setVar] using hV₅))
  let σ₈ := σ₇.setVar "eta.denominator" (fixedAgentEtaDenominator n m V)
  have hDenRun : Run B (.assign "eta.denominator" (fixedAgentEtaDenominatorExpr n))
      σ₇ σ₈ 12 :=
    Run.assign (hDenEval σ₇
      (by simpa [σ₇, σ₆, Env.setVar] using hm₅)
      (by simp [σ₇, Env.setVar])
      (by simp [σ₇, σ₆, Env.setVar]))
  have hRhoTail := hRhoRun.seq hDenRun
  have hGramTail := hGramRun.seq hRhoTail
  have hPowerTail := hPowerRun.seq hGramTail
  have hExponentTail := hExponentRun.seq hPowerTail
  have hBaseTail := hBaseRun.seq hExponentTail
  have hFactTail := hFactRun.seq hBaseTail
  have hRun : Run B (fixedAgentEtaDenominatorProgram n) σ σ₈
      (2 + (12 * (n + 1) + 8 + (20 + (2 +
        (12 * (n + 1) + 8 + (4 + (18 + 12))))))) :=
    hInit.seq hFactTail
  refine ⟨σ₈, hRun.mono (by omega), ?_, ?_, ?_⟩
  · simp [σ₈, Env.setVar]
  · simpa [σ₈, σ₇, σ₆, Env.setVar] using hm₅
  · simpa [σ₈, σ₇, σ₆, Env.setVar] using hV₅

end FairDivision.FE
