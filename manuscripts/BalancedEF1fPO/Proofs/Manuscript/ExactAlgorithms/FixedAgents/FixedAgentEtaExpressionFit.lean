import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaMachine
import Mathlib.Tactic

/-!
# Bounded evaluation of the FE eta arithmetic circuit

Every IMP+ arithmetic node checks that its result fits below the RAM
base. The fields below name all intermediate values in the fixed eta
circuit. Four source lemmas derive the exact `Expr.evalB` equations from
these explicit inequalities, leaving only a numeric bound on those
intermediates.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The value of the inner affine factor of the Gram power base. -/
def fixedAgentEtaInner (m V : ℕ) : ℕ :=
  2 * (m * V) + 1

/-- The value before multiplication by four in the rho factor. -/
def fixedAgentEtaOuter (n m V : ℕ) : ℕ :=
  (2 * n + 4) * n * m * (V + 1)

/-- Every bounded arithmetic node in the explicit eta producer. -/
structure FixedAgentEtaArithmeticFit
    (B n m V : ℕ) : Prop where
  one : 1 < B
  two : 2 < B
  four : 4 < B
  five : 5 < B
  thirtyTwo : 32 < B
  nWord : n < B
  mWord : m < B
  vWord : V < B
  nSucc : n + 1 < B
  mSucc : m + 1 < B
  vSucc : V + 1 < B
  mv : m * V < B
  twiceMv : 2 * (m * V) < B
  inner : fixedAgentEtaInner m V < B
  innerSquare : fixedAgentEtaInner m V *
    fixedAgentEtaInner m V < B
  baseProduct : (n + 1) *
    (fixedAgentEtaInner m V * fixedAgentEtaInner m V) < B
  base : fixedAgentEtaPowerBase n m V < B
  twiceN : 2 * n < B
  twiceNPlusFour : 2 * n + 4 < B
  outerFirst : (2 * n + 4) * n < B
  outerSecond : (2 * n + 4) * n * m < B
  outer : fixedAgentEtaOuter n m V < B
  fourOuter : 4 * fixedAgentEtaOuter n m V < B
  factor : fixedAgentEtaRhoFactor n m V < B
  thirtyTwoN : 32 * n < B
  thirtyTwoNFactor : 32 * n *
    fixedAgentEtaRhoFactor n m V < B
  «prefix» : 32 * n * fixedAgentEtaRhoFactor n m V *
    (m + 1) < B
  factorial : (n + 1).factorial < B
  power : fixedAgentEtaPowerBase n m V ^ (n + 1) < B
  gram : fixedAgentGramD n m V < B
  denominator : fixedAgentEtaDenominator n m V < B

/-- A finite sum of every arithmetic subexpression used by the eta
circuit. The sum has a fixed number of terms and therefore a polynomial
binary length once each named term does. -/
def fixedAgentEtaCircuitEnvelope (n m V : ℕ) : ℕ :=
  100 +
  (n + 1) + (m + 1) + (V + 1) +
  (m * V) + (2 * (m * V)) +
  fixedAgentEtaInner m V +
  (fixedAgentEtaInner m V * fixedAgentEtaInner m V) +
  ((n + 1) * (fixedAgentEtaInner m V *
    fixedAgentEtaInner m V)) +
  fixedAgentEtaPowerBase n m V +
  (2 * n) + (2 * n + 4) +
  ((2 * n + 4) * n) +
  ((2 * n + 4) * n * m) +
  fixedAgentEtaOuter n m V +
  (4 * fixedAgentEtaOuter n m V) +
  fixedAgentEtaRhoFactor n m V +
  (32 * n) +
  (32 * n * fixedAgentEtaRhoFactor n m V) +
  (32 * n * fixedAgentEtaRhoFactor n m V * (m + 1)) +
  (n + 1).factorial +
  (fixedAgentEtaPowerBase n m V ^ (n + 1)) +
  fixedAgentGramD n m V +
  fixedAgentEtaDenominator n m V

/-- Every machine arithmetic node fits whenever this displayed
fixed-length sum fits. -/
theorem fixedAgentEtaArithmeticFit_of_envelope
    (B n m V : ℕ)
    (hEnvelope : fixedAgentEtaCircuitEnvelope n m V < B) :
    FixedAgentEtaArithmeticFit B n m V := by
  constructor <;>
    dsimp [fixedAgentEtaCircuitEnvelope] at hEnvelope <;>
    omega

/-- The nested power-base expression evaluates exactly, provided all
its displayed intermediate words fit. -/
theorem fixedAgentEtaBaseExpr_evalB
    (B n m V : ℕ) (h : FixedAgentEtaArithmeticFit B n m V)
    (σ : Env) (hm : σ.vars "family.m" = m)
    (hV : σ.vars "value.max" = V) :
    (fixedAgentEtaBaseExpr n).evalB B σ =
      some (fixedAgentEtaPowerBase n m V) := by
  let z := fixedAgentEtaInner m V
  have hmEval : (Expr.var "family.m").evalB B σ = some m := by
    simpa [hm] using
      (evalB_var (B := B) (σ := σ)
        (x := "family.m") (by simpa only [hm] using h.mWord))
  have hVEval : (Expr.var "value.max").evalB B σ = some V := by
    simpa [hV] using
      (evalB_var (B := B) (σ := σ)
        (x := "value.max") (by simpa only [hV] using h.vWord))
  have hMV :
      (Expr.mul (.var "family.m") (.var "value.max")).evalB B σ =
        some (m * V) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) hmEval hVEval h.mv)
  have hTwice :
      (Expr.mul (.lit 2)
        (.mul (.var "family.m") (.var "value.max"))).evalB B σ =
        some (2 * (m * V)) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit h.two) hMV h.twiceMv)
  have hz :
      (Expr.add
        (.mul (.lit 2)
          (.mul (.var "family.m") (.var "value.max")))
        (.lit 1)).evalB B σ = some z := by
    simpa [z, fixedAgentEtaInner, Bop.apply_add] using
      (evalB_bin (op := .add) hTwice (evalB_lit h.one) h.inner)
  have hSquare :
      (Expr.mul
        (.add (.mul (.lit 2)
          (.mul (.var "family.m") (.var "value.max")))
          (.lit 1))
        (.add (.mul (.lit 2)
          (.mul (.var "family.m") (.var "value.max")))
          (.lit 1))).evalB B σ = some (z * z) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) hz hz h.innerSquare)
  have hProduct :
      (Expr.mul (.lit (n + 1))
        (.mul
          (.add (.mul (.lit 2)
            (.mul (.var "family.m") (.var "value.max")))
            (.lit 1))
          (.add (.mul (.lit 2)
            (.mul (.var "family.m") (.var "value.max")))
            (.lit 1)))).evalB B σ =
        some ((n + 1) * (z * z)) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit h.nSucc) hSquare h.baseProduct)
  have hBaseWord : (n + 1) * (z * z) + 1 < B := by
    simpa only [fixedAgentEtaPowerBase, z, fixedAgentEtaInner, pow_two] using h.base
  have hEnd := evalB_bin (op := .add) hProduct
    (evalB_lit h.one) hBaseWord
  simpa [fixedAgentEtaBaseExpr, fixedAgentEtaPowerBase,
    z, fixedAgentEtaInner, Bop.apply_add, pow_two,
    Nat.mul_assoc] using hEnd

/-- The Gram factor is one bounded multiplication. -/
theorem fixedAgentEtaGramExpr_evalB
    (B n m V : ℕ) (h : FixedAgentEtaArithmeticFit B n m V)
    (σ : Env)
    (hFact : σ.vars "factorial.value" = (n + 1).factorial)
    (hPower : σ.vars "power.value" =
      fixedAgentEtaPowerBase n m V ^ (n + 1)) :
    (Expr.mul (.var "factorial.value")
      (.var "power.value")).evalB B σ =
        some (fixedAgentGramD n m V) := by
  have hf : (Expr.var "factorial.value").evalB B σ =
      some ((n + 1).factorial) := by
    simpa only [hFact] using
      (evalB_var (B := B) (σ := σ) (x := "factorial.value")
        (by simpa only [hFact] using h.factorial))
  have hp : (Expr.var "power.value").evalB B σ =
      some (fixedAgentEtaPowerBase n m V ^ (n + 1)) := by
    simpa only [hPower] using
      (evalB_var (B := B) (σ := σ) (x := "power.value")
        (by simpa only [hPower] using h.power))
  simpa [hFact, hPower, Bop.apply_mul,
    fixedAgentGramD_factor_power] using
      (evalB_bin (op := .mul) hf hp h.gram)

/-- The rho factor expression evaluates exactly from the displayed
natural arithmetic nodes. -/
theorem fixedAgentEtaRhoFactorExpr_evalB
    (B n m V : ℕ) (h : FixedAgentEtaArithmeticFit B n m V)
    (σ : Env) (hm : σ.vars "family.m" = m)
    (hV : σ.vars "value.max" = V) :
    (fixedAgentEtaRhoFactorExpr n).evalB B σ =
      some (fixedAgentEtaRhoFactor n m V) := by
  have hn := evalB_lit (B := B) (σ := σ) h.nWord
  have hmEval : (Expr.var "family.m").evalB B σ = some m := by
    simpa only [hm] using
      (evalB_var (B := B) (σ := σ) (x := "family.m")
        (by simpa only [hm] using h.mWord))
  have hVEval : (Expr.var "value.max").evalB B σ = some V := by
    simpa only [hV] using
      (evalB_var (B := B) (σ := σ) (x := "value.max")
        (by simpa only [hV] using h.vWord))
  have h2n : (Expr.mul (.lit 2) (.lit n)).evalB B σ =
      some (2 * n) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit h.two) hn h.twiceN)
  have h2n4 :
      (Expr.add (.mul (.lit 2) (.lit n)) (.lit 4)).evalB B σ =
      some (2 * n + 4) := by
    simpa [Bop.apply_add] using
      (evalB_bin (op := .add) h2n (evalB_lit h.four) h.twiceNPlusFour)
  have hFirst :
      (Expr.mul
        (.add (.mul (.lit 2) (.lit n)) (.lit 4))
        (.lit n)).evalB B σ = some ((2 * n + 4) * n) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) h2n4 hn h.outerFirst)
  have hSecond :
      (Expr.mul
        (.mul (.add (.mul (.lit 2) (.lit n)) (.lit 4))
          (.lit n))
        (.var "family.m")).evalB B σ =
      some ((2 * n + 4) * n * m) := by
    simpa [Bop.apply_mul, hm] using
      (evalB_bin (op := .mul) hFirst hmEval h.outerSecond)
  have hVSucc :
      (Expr.add (.var "value.max") (.lit 1)).evalB B σ =
        some (V + 1) := by
    simpa [Bop.apply_add, hV] using
      (evalB_bin (op := .add) hVEval (evalB_lit h.one) h.vSucc)
  have hOuter :
      (Expr.mul
        (.mul
          (.mul (.add (.mul (.lit 2) (.lit n)) (.lit 4))
            (.lit n))
          (.var "family.m"))
        (.add (.var "value.max") (.lit 1))).evalB B σ =
      some (fixedAgentEtaOuter n m V) := by
    simpa [fixedAgentEtaOuter, Bop.apply_mul] using
      (evalB_bin (op := .mul) hSecond hVSucc h.outer)
  have hFourOuter :
      (Expr.mul (.lit 4)
        (.mul
          (.mul
            (.mul (.add (.mul (.lit 2) (.lit n)) (.lit 4))
              (.lit n))
            (.var "family.m"))
          (.add (.var "value.max") (.lit 1)))).evalB B σ =
      some (4 * fixedAgentEtaOuter n m V) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit h.four) hOuter h.fourOuter)
  have hEnd := evalB_bin (op := .add) hFourOuter
    (evalB_lit h.five) h.factor
  simpa [fixedAgentEtaRhoFactorExpr,
    fixedAgentEtaRhoFactor,
    fixedAgentEtaOuter, Bop.apply_add,
    Nat.mul_assoc] using hEnd

/-- The final denominator expression evaluates from the saved factor
and Gram denominator. -/
theorem fixedAgentEtaDenominatorExpr_evalB
    (B n m V : ℕ) (h : FixedAgentEtaArithmeticFit B n m V)
    (σ : Env) (hm : σ.vars "family.m" = m)
    (hFactor : σ.vars "eta.rhoFactor" =
      fixedAgentEtaRhoFactor n m V)
    (hGram : σ.vars "gram.value" = fixedAgentGramD n m V) :
    (fixedAgentEtaDenominatorExpr n).evalB B σ =
      some (fixedAgentEtaDenominator n m V) := by
  have hn := evalB_lit (B := B) (σ := σ) h.nWord
  have hFirst :
      (Expr.mul (.lit 32) (.lit n)).evalB B σ =
        some (32 * n) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit h.thirtyTwo) hn h.thirtyTwoN)
  have hFactorEval : (Expr.var "eta.rhoFactor").evalB B σ =
      some (fixedAgentEtaRhoFactor n m V) := by
    simpa only [hFactor] using
      (evalB_var (B := B) (σ := σ) (x := "eta.rhoFactor")
        (by simpa only [hFactor] using h.factor))
  have hSecond :
      (Expr.mul
        (.mul (.lit 32) (.lit n))
        (.var "eta.rhoFactor")).evalB B σ =
      some (32 * n * fixedAgentEtaRhoFactor n m V) := by
    simpa [Bop.apply_mul, hFactor] using
      (evalB_bin (op := .mul) hFirst hFactorEval h.thirtyTwoNFactor)
  have hmEval : (Expr.var "family.m").evalB B σ = some m := by
    simpa only [hm] using
      (evalB_var (B := B) (σ := σ) (x := "family.m")
        (by simpa only [hm] using h.mWord))
  have hMSucc :
      (Expr.add (.var "family.m") (.lit 1)).evalB B σ =
      some (m + 1) := by
    simpa [Bop.apply_add, hm] using
      (evalB_bin (op := .add) hmEval (evalB_lit h.one) h.mSucc)
  have hPrefix :
      (Expr.mul
        (.mul (.mul (.lit 32) (.lit n))
          (.var "eta.rhoFactor"))
        (.add (.var "family.m") (.lit 1))).evalB B σ =
      some (32 * n * fixedAgentEtaRhoFactor n m V *
        (m + 1)) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) hSecond hMSucc h.«prefix»)
  have hGramEval : (Expr.var "gram.value").evalB B σ =
      some (fixedAgentGramD n m V) := by
    simpa only [hGram] using
      (evalB_var (B := B) (σ := σ) (x := "gram.value")
        (by simpa only [hGram] using h.gram))
  have hEnd := evalB_bin (op := .mul) hPrefix hGramEval h.denominator
  simpa [fixedAgentEtaDenominatorExpr,
    fixedAgentEtaDenominator,
    Bop.apply_mul, Nat.mul_assoc] using hEnd

end FairDivision.FE
