import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentFullOrdinaryPreprocessorRAMCore
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentPreprocessorExtentData
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductPreprocessorOutputData
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentFullPreprocessorCost
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentPreprocessorAffineBits
import ArithmeticPrograms.LinearProgramming.LaxLengthResetPrelude
import Lax808846Proofs.Tactic

/-!
# One ordinary product-denominator preprocessor with runtime agent count

Denominator clearing, value scanning and the grouped writer already read all
varying dimensions from registers. Only the radius syntax formerly fixed n.
Here its n and n+1 leaves read two protected registers initialized from the
literal input header. The same original-input numeric-fit lemmas and the same
factorial/power loops prove the identical radius and staged integer table.

The output retains n before the exact existing selected-minor ordinary tape.
The positive large-item branch is the typed domain; zero-agent words have no
mathematical instance in this branch. Source writing only.
-/

set_option autoImplicit false

namespace FairDivision.FE.UniformProductPreprocessorRAM

open FairDivision.FE FairDivision.Optimization.LaxLengthResetPrelude
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open Lax759944.BinaryWordEncoding

structure Input where
  n : ℕ
  m : ℕ
  positive : 0 < n
  enough : n ≤ m
  values : Fin n → Fin m → ℚ

def fixedInput (a : Input) : FixedAgentProductInput a.n := ⟨a.m,a.values⟩

def inputWords (a : Input) : List ℕ := a.n :: fixedAgentProductInputWords (fixedInput a)

def outputWords (a : Input) : List ℕ :=
  a.n :: fixedAgentProductPreprocessorOutputWords a.positive ⟨0,a.positive⟩ (fixedInput a)

abbrev agentRegister : String := "uniform.product.agents"
abbrev successorRegister : String := "uniform.product.agentsPlusOne"

def baseExpr : Expr :=
  let z : Expr := .add (.mul (.lit 2)
    (.mul (.var "family.m") (.var "value.max"))) (.lit 1)
  .add (.mul (.var successorRegister) (.mul z z)) (.lit 1)

def rhoExpr : Expr := .add
  (.mul (.lit 4)
    (.mul (.mul (.mul (.add (.mul (.lit 2) (.var agentRegister)) (.lit 4))
      (.var agentRegister)) (.var "family.m"))
      (.add (.var "value.max") (.lit 1)))) (.lit 5)

def denominatorExpr : Expr := .mul
  (.mul (.mul (.mul (.lit 32) (.var agentRegister)) (.var "eta.rhoFactor"))
    (.add (.var "family.m") (.lit 1))) (.var "gram.value")

def denominatorProgram : Com :=
  .seq (.assign "factorial.n" (.var successorRegister))
    (.seq Lax109476Proofs.RamNaturalPower.factorial
      (.seq (.assign "power.base" baseExpr)
        (.seq (.assign "power.exponent" (.var successorRegister))
          (.seq Lax109476Proofs.RamNaturalPower.power
            (.seq (.assign "gram.value"
              (.mul (.var "factorial.value") (.var "power.value")))
              (.seq (.assign "eta.rhoFactor" rhoExpr)
                (.assign "eta.denominator" denominatorExpr)))))))

def etaProgram : Com := .seq denominatorProgram fixedAgentEtaRadiusRegisterProgram

/-- Replacing a literal leaf by a protected scalar leaf preserves the whole
bounded expression evaluation, including every intermediate overflow guard. -/
theorem radius_expressions (B n m V : ℕ) (hFit : FixedAgentEtaWordFit B n m V)
    (σ : Env) (hn : σ.vars agentRegister = n)
    (hnp : σ.vars successorRegister = n+1) :
    (σ.vars "family.m" = m → σ.vars "value.max" = V →
      baseExpr.evalB B σ = some (fixedAgentEtaPowerBase n m V)) ∧
    (σ.vars "family.m" = m → σ.vars "value.max" = V →
      rhoExpr.evalB B σ = some (fixedAgentEtaRhoFactor n m V)) ∧
    (σ.vars "family.m" = m →
      σ.vars "eta.rhoFactor" = fixedAgentEtaRhoFactor n m V →
      σ.vars "gram.value" = fixedAgentGramD n m V →
      denominatorExpr.evalB B σ = some (fixedAgentEtaDenominator n m V)) := by
  refine ⟨?_,?_,?_⟩
  · intro hm hV
    simpa only [baseExpr,fixedAgentEtaBaseExpr,Expr.evalB,hnp] using hFit.baseEval σ hm hV
  · intro hm hV
    simpa only [rhoExpr,fixedAgentEtaRhoFactorExpr,Expr.evalB,hn] using hFit.rhoEval σ hm hV
  · intro hm hFactor hGram
    simpa only [denominatorExpr,fixedAgentEtaDenominatorExpr,Expr.evalB,hn] using
      hFit.denominatorEval σ hm hFactor hGram

/-- The runtime-n radius uses the original manuscript formula with exactly
its former number of source instructions. Protected dimensions are retained. -/
theorem eta_spec (B n m V : ℕ) (hn : 0 < n)
    (hFit : FixedAgentEtaWordFit B n m V) :
    Spec B
      (fun σ => σ.vars agentRegister = n ∧ σ.vars successorRegister = n+1 ∧
        σ.vars "family.m" = m ∧ σ.vars "value.max" = V)
      etaProgram
      (fun σ τ => Value "fe.radius" (fixedAgentEtaQ n m V) τ ∧
        τ.vars "family.m" = m ∧ τ.vars "value.max" = V ∧
        τ.vars agentRegister = n ∧ τ.vars successorRegister = n+1 ∧ τ.arrs = σ.arrs)
      (24*(n+1)+206) := by
  have hFact := Lax109476Proofs.RamNaturalPower.factorial_spec B (n+1)
    hFit.limit hFit.factorial
  have hPower := Lax109476Proofs.RamNaturalPower.power_spec B
    (fixedAgentEtaPowerBase n m V) (n+1) hFit.baseOne hFit.base hFit.limit hFit.power
  have hRadius := fixedAgentEtaRadiusRegisterProgram_spec B n m V hn
    hFit.one hFit.denominator
  have hExpr := radius_expressions B n m V hFit
  have hLimit : n + 1 < B := hFit.limit
  rintro σ ⟨hAgent, hSuccessor, hm, hV⟩
  let σ₁ := σ.setVar "factorial.n" (n + 1)
  have hSuccessorEval : (Expr.var successorRegister).evalB B σ = some (n + 1) := by
    simpa only [hSuccessor] using
      (evalB_var (B := B) (σ := σ) (x := successorRegister)
        (by simpa only [hSuccessor] using hLimit))
  have hInit : Run B (.assign "factorial.n" (.var successorRegister)) σ σ₁ 2 :=
    Run.assign hSuccessorEval
  obtain ⟨σ₂, hFactRun, hFactValue, _⟩ := hFact σ₁ (by
    simp [σ₁, Env.setVar])
  have hm₂ : σ₂.vars "family.m" = m := by
    rw [hFactRun.frame_var "family.m" (by decide)]
    simpa [σ₁, Env.setVar] using hm
  have hV₂ : σ₂.vars "value.max" = V := by
    rw [hFactRun.frame_var "value.max" (by decide)]
    simpa [σ₁, Env.setVar] using hV
  have hAgent₂ : σ₂.vars agentRegister = n := by
    rw [hFactRun.frame_var agentRegister (by decide)]
    simpa [σ₁, Env.setVar, agentRegister] using hAgent
  have hSuccessor₂ : σ₂.vars successorRegister = n + 1 := by
    rw [hFactRun.frame_var successorRegister (by decide)]
    simpa [σ₁, Env.setVar, successorRegister] using hSuccessor
  let σ₃ := σ₂.setVar "power.base" (fixedAgentEtaPowerBase n m V)
  have hBaseRun : Run B (.assign "power.base" baseExpr) σ₂ σ₃ 20 :=
    Run.assign ((hExpr σ₂ hAgent₂ hSuccessor₂).1 hm₂ hV₂)
  let σ₄ := σ₃.setVar "power.exponent" (n + 1)
  have hSuccessor₃ : σ₃.vars successorRegister = n + 1 := by
    simpa [σ₃, Env.setVar, successorRegister] using hSuccessor₂
  have hExponentEval : (Expr.var successorRegister).evalB B σ₃ = some (n + 1) := by
    simpa only [hSuccessor₃] using
      (evalB_var (B := B) (σ := σ₃) (x := successorRegister)
        (by simpa only [hSuccessor₃] using hLimit))
  have hExponentRun : Run B (.assign "power.exponent" (.var successorRegister))
      σ₃ σ₄ 2 :=
    Run.assign hExponentEval
  obtain ⟨σ₅, hPowerRun, hPowerValue, _⟩ := hPower σ₄ (by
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
  have hAgent₅ : σ₅.vars agentRegister = n := by
    rw [hPowerRun.frame_var agentRegister (by decide)]
    simpa [σ₄, σ₃, Env.setVar, agentRegister] using hAgent₂
  have hSuccessor₅ : σ₅.vars successorRegister = n + 1 := by
    rw [hPowerRun.frame_var successorRegister (by decide)]
    simpa [σ₄, σ₃, Env.setVar, successorRegister] using hSuccessor₂
  let σ₆ := σ₅.setVar "gram.value" (fixedAgentGramD n m V)
  have hGramRun : Run B
      (.assign "gram.value" (.mul (.var "factorial.value") (.var "power.value")))
      σ₅ σ₆ 4 :=
    Run.assign (hFit.gramEval σ₅ hFact₅ hPowerValue)
  let σ₇ := σ₆.setVar "eta.rhoFactor" (fixedAgentEtaRhoFactor n m V)
  have hAgent₆ : σ₆.vars agentRegister = n := by
    simpa [σ₆, Env.setVar, agentRegister] using hAgent₅
  have hSuccessor₆ : σ₆.vars successorRegister = n + 1 := by
    simpa [σ₆, Env.setVar, successorRegister] using hSuccessor₅
  have hRhoRun : Run B (.assign "eta.rhoFactor" rhoExpr) σ₆ σ₇ 18 :=
    Run.assign ((hExpr σ₆ hAgent₆ hSuccessor₆).2.1
      (by simpa [σ₆, Env.setVar] using hm₅)
      (by simpa [σ₆, Env.setVar] using hV₅))
  let σ₈ := σ₇.setVar "eta.denominator" (fixedAgentEtaDenominator n m V)
  have hAgent₇ : σ₇.vars agentRegister = n := by
    simpa [σ₇, Env.setVar, agentRegister] using hAgent₆
  have hSuccessor₇ : σ₇.vars successorRegister = n + 1 := by
    simpa [σ₇, Env.setVar, successorRegister] using hSuccessor₆
  have hDenRun : Run B (.assign "eta.denominator" denominatorExpr) σ₇ σ₈ 12 :=
    Run.assign ((hExpr σ₇ hAgent₇ hSuccessor₇).2.2
      (by simpa [σ₇, σ₆, Env.setVar] using hm₅)
      (by simp [σ₇, Env.setVar])
      (by simp [σ₇, σ₆, Env.setVar]))
  have hRhoTail := hRhoRun.seq hDenRun
  have hGramTail := hGramRun.seq hRhoTail
  have hPowerTail := hPowerRun.seq hGramTail
  have hExponentTail := hExponentRun.seq hPowerTail
  have hBaseTail := hBaseRun.seq hExponentTail
  have hFactTail := hFactRun.seq hBaseTail
  have hDenominatorRun : Run B denominatorProgram σ σ₈
      (2 + (12 * (n + 1) + 8 + (20 + (2 +
        (12 * (n + 1) + 8 + (4 + (18 + 12))))))) :=
    hInit.seq hFactTail
  obtain ⟨σ₉, hRadiusRun, hValue, _⟩ := hRadius σ₈ (by
    simp [σ₈, Env.setVar])
  have hRun := hDenominatorRun.seq hRadiusRun
  refine ⟨σ₉, hRun.mono (by omega), hValue, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRadiusRun.frame_var "family.m" (by decide)]
    simpa [σ₈, σ₇, σ₆, Env.setVar] using hm₅
  · rw [hRadiusRun.frame_var "value.max" (by decide)]
    simpa [σ₈, σ₇, σ₆, Env.setVar] using hV₅
  · rw [hRadiusRun.frame_var agentRegister (by decide)]
    simpa [σ₈, Env.setVar, agentRegister] using hAgent₇
  · rw [hRadiusRun.frame_var successorRegister (by decide)]
    simpa [σ₈, Env.setVar, successorRegister] using hSuccessor₇
  · exact (hRadiusRun.frame_arrs_eqOn (by decide)).trans
      (hDenominatorRun.frame_arrs_eqOn (by decide))

def core : Com := .seq fixedAgentProductPreprocessor
  (.seq fixedAgentProductValueScanProgram (.seq etaProgram fixedAgentWriteOrdinaryInput))

/-- Same original table, same integer center and same radius as the existing
fixed-agent staged input; neither is supplied as input. -/
theorem core_spec_with_max (a : Input) :
    let B := fixedAgentFullPreprocessorBase a.values
    Spec B
      (fun σ => σ.inp = fixedAgentProductInputWords (fixedInput a) ∧
        σ.vars agentRegister = a.n ∧ σ.vars successorRegister = a.n+1 ∧
        σ.arrs "fe.reference.s" = List.replicate (a.n*a.m) 0 ∧
        σ.arrs "fe.reference.n" = List.replicate (a.n*a.m) 0 ∧
        σ.arrs "fe.reference.d" = List.replicate (a.n*a.m) 0 ∧
        (σ.arrs "fe.scaled.s").length = a.n*a.m ∧
        (σ.arrs "fe.scaled.n").length = a.n*a.m ∧
        (σ.arrs "fe.scaled.d").length = a.n*a.m)
      core (fun σ τ => τ.out = σ.out ++ (outputWords a).tail ∧ τ.inp = [] ∧
        τ.vars "value.max" = rationalTableValueBound (fixedAgentProductScaledValues a.values))
      (fixedAgentFullPreprocessorCost a.n a.m (rationalTableInputBits a.values)) := by
  dsimp only
  let L := rationalTableInputBits a.values
  let M := fixedAgentProductScaleM L
  let B := fixedAgentFullPreprocessorBase a.values
  let V := rationalTableValueBound (fixedAgentProductScaledValues a.values)
  let xs := List.ofFn (fixedAgentProductCenter a.values)
  let radius := fixedAgentEtaQ a.n a.m V
  have hNumeric := fixedAgentFullPreprocessorBase_numeric a.values
  have hInputHeight : ∀ t,Height (fixedAgentFlatRationalValues a.values t) M :=
    fixedAgentFlatRational_height_le_inputBits a.values L le_rfl
  have hArithmetic := fixedAgentEtaArithmeticFit_of_envelope B a.n a.m V
    (fixedAgentFullPreprocessorBase_etaEnvelope a.values)
  have hLoop := fixedAgentEta_numericFit_of_den_lt B a.n a.m V a.positive
    hNumeric.2.2.2.2.2.2
  have hFit : FixedAgentEtaWordFit B a.n a.m V :=
    ⟨hLoop.1,hLoop.2.1,hLoop.2.2.1,hLoop.2.2.2.1,hLoop.2.2.2.2.1,
      hLoop.2.2.2.2.2,hNumeric.2.2.2.2.2.2,
      fixedAgentEtaBaseExpr_evalB B a.n a.m V hArithmetic,
      fixedAgentEtaGramExpr_evalB B a.n a.m V hArithmetic,
      fixedAgentEtaRhoFactorExpr_evalB B a.n a.m V hArithmetic,
      fixedAgentEtaDenominatorExpr_evalB B a.n a.m V hArithmetic⟩
  have hPre := fixedAgentProductPreprocessor_spec a.values B M
    hNumeric.1 hNumeric.2.1 hNumeric.2.2.1 hNumeric.2.2.2.1
    (by
      dsimp only [M, fixedAgentProductScaleM]
      exact Nat.one_le_pow (L + 2) 2 (by decide)) hNumeric.2.2.2.2.1
    (by intro q hq; obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hq; exact hInputHeight t)
    hInputHeight (fixedAgentProductDenominator_le_inputBound a.values L le_rfl)
  have hScan := fixedAgentProductValueScanProgram_spec a.values B hNumeric.1
    hNumeric.2.2.2.1 (fixedAgentFullPreprocessor_scaled_word_fit a.values)
  have hEta := eta_spec B a.n a.m V a.positive hFit
  have hWriter := fixedAgentWriteOrdinaryInput_spec B (fixedAgentScaledHeight L)
    a.m xs radius hNumeric.1 hNumeric.2.2.2.2.2.1 hNumeric.2.2.1
    (by simpa [xs] using hNumeric.2.2.2.1)
    (fixedAgentFullPreprocessor_scaled_height a.values)
    (by simpa [radius,fixedAgentEtaQ_num_eq_one a.positive] using hNumeric.1)
    (by simpa [radius,fixedAgentEtaQ_den_eq a.positive] using hFit.denominator)
  intro σ ⟨hInput,hn,hnp,hRs,hRn,hRd,hSs,hSn,hSd⟩
  obtain ⟨υ,hp,hScaled,hm,hN,hInp⟩ := hPre σ
    ⟨hInput,hRs,hRn,hRd,hSs,hSn,hSd⟩
  obtain ⟨ρ,hs,hV,hArrays,hCount⟩ := hScan υ ⟨hScaled,hN⟩
  have hnρ : ρ.vars agentRegister = a.n := by
    rw [(hp.seq hs).frame_var _ (by decide)]; exact hn
  have hnpρ : ρ.vars successorRegister = a.n+1 := by
    rw [(hp.seq hs).frame_var _ (by decide)]; exact hnp
  have hmρ : ρ.vars "family.m" = a.m := (hs.frame_var _ (by decide)).trans hm
  obtain ⟨κ,he,hRadius,hmκ,hVκ,hnκ,hnpκ,hArraysκ⟩ :=
    hEta ρ ⟨hnρ,hnpρ,hmρ,hV⟩
  have hRepκ : Represents "fe.scaled" xs κ := by
    simpa [xs, fixedAgentProductCenter, Represents, Function.comp_def,
      hArraysκ, hArrays] using hScaled
  have hCountκ : κ.vars "coordinate.n" = xs.length := by
    rw [he.frame_var _ (by decide)]
    simpa [xs] using hCount
  obtain ⟨τ,hw,hOut⟩ := hWriter κ ⟨hRepκ,hRadius,hmκ,hCountκ⟩
  have hEmpty : τ.inp = [] := by
    rw [hw.frame_inp (by decide),he.frame_inp (by decide),hs.frame_inp (by decide)]
    exact hInp
  have hOutκ : κ.out = σ.out := by
    rw [he.out_eq (by decide),hs.out_eq (by decide),hp.out_eq (by decide)]
  have hMaximum : τ.vars "value.max" = V :=
    (hw.frame_var "value.max" (by decide)).trans hVκ
  refine ⟨τ,?_,?_,hEmpty,hMaximum⟩
  · apply (hp.seq (hs.seq (he.seq hw))).mono
    have hLength : xs.length = a.n * a.m := by simp only [xs, List.length_ofFn]
    simp only [hLength, fixedAgentFullPreprocessorCost, M, L]
    omega
  · have hTape : (outputWords a).tail = [a.m, xs.length] ++
        xs.map rationalSign ++ xs.map (fun q => q.num.natAbs) ++
        xs.map (fun q => q.den) ++ Lax109476.RationalEncoding.encodeRational radius := rfl
    rw [hOut, hOutκ, hTape]
    simp only [List.append_assoc]


theorem core_spec (a : Input) :
    let B := fixedAgentFullPreprocessorBase a.values
    Spec B
      (fun σ => σ.inp = fixedAgentProductInputWords (fixedInput a) ∧
        σ.vars agentRegister = a.n ∧ σ.vars successorRegister = a.n+1 ∧
        σ.arrs "fe.reference.s" = List.replicate (a.n*a.m) 0 ∧
        σ.arrs "fe.reference.n" = List.replicate (a.n*a.m) 0 ∧
        σ.arrs "fe.reference.d" = List.replicate (a.n*a.m) 0 ∧
        (σ.arrs "fe.scaled.s").length = a.n*a.m ∧
        (σ.arrs "fe.scaled.n").length = a.n*a.m ∧
        (σ.arrs "fe.scaled.d").length = a.n*a.m)
      core (fun σ τ => τ.out = σ.out ++ (outputWords a).tail ∧ τ.inp = [])
      (fixedAgentFullPreprocessorCost a.n a.m (rationalTableInputBits a.values)) := by
  dsimp only
  intro σ hσ
  obtain ⟨τ,hRun,hOut,hInput,hMaximum⟩ := core_spec_with_max a σ hσ
  exact ⟨τ,hRun,hOut,hInput⟩

def program : Com := .seq lengthReset
  (.seq (.read agentRegister)
    (.seq (.assign successorRegister (.add (.var agentRegister) (.lit 1)))
      (.seq (.write (.var agentRegister)) core)))

def extent (a : Input) : String → ℕ := fixedAgentPreprocessorExtent (a.n*a.m)

def runCost (a : Input) : ℕ :=
  10 + fixedAgentFullPreprocessorCost a.n a.m (rationalTableInputBits a.values)

/-- One physical command, with no n in its syntax or automatic layout. -/
theorem program_spec_with_max (a : Input) :
    Spec (fixedAgentFullPreprocessorBase a.values)
      (fun σ => σ = initEnv (extent a) ((inputWords a).length :: inputWords a))
      program (fun _ τ => τ.out = outputWords a ∧
        τ.vars "value.max" = rationalTableValueBound (fixedAgentProductScaledValues a.values))
      (runCost a) := by
  let B := fixedAgentFullPreprocessorBase a.values
  have hNumeric := fixedAgentFullPreprocessorBase_numeric a.values
  have hEta := fixedAgentEta_numericFit_of_den_lt B a.n a.m
    (rationalTableValueBound (fixedAgentProductScaledValues a.values)) a.positive
    hNumeric.2.2.2.2.2.2
  have hSuccessorBound : a.n + 1 < B := hEta.2.1
  have hnB : a.n < B := (Nat.lt_succ_self a.n).trans hSuccessorBound
  let σ₀ := initEnv (extent a) ((inputWords a).length :: inputWords a)
  let σ₁ := initEnv (extent a) (inputWords a)
  have hReset : Run B lengthReset σ₀ σ₁ 3 :=
    lengthReset_run B (extent a) (inputWords a)
      (Nat.zero_lt_one.trans hNumeric.1)
  let σ₂ : Env := {σ₁.setVar agentRegister a.n with
    inp := fixedAgentProductInputWords (fixedInput a)}
  have hRead : Run B (.read agentRegister) σ₁ σ₂ 1 :=
    Run.read (by rfl)
  have hAgent₂ : σ₂.vars agentRegister = a.n := by
    simp [σ₂, Env.setVar]
  have hAgentEval₂ : (Expr.var agentRegister).evalB B σ₂ = some a.n := by
    simpa only [hAgent₂] using
      (evalB_var (B := B) (σ := σ₂) (x := agentRegister)
        (by simpa only [hAgent₂] using hnB))
  let σ₃ := σ₂.setVar successorRegister (a.n + 1)
  have hSuccessor : Run B
      (.assign successorRegister (.add (.var agentRegister) (.lit 1))) σ₂ σ₃ 4 :=
    Run.assign (evalB_bin (op := .add) hAgentEval₂ (evalB_lit hNumeric.1) hSuccessorBound)
  have hAgent₃ : σ₃.vars agentRegister = a.n := by
    simp [σ₃, σ₂, Env.setVar, agentRegister, successorRegister]
  have hAgentEval₃ : (Expr.var agentRegister).evalB B σ₃ = some a.n := by
    simpa only [hAgent₃] using
      (evalB_var (B := B) (σ := σ₃) (x := agentRegister)
        (by simpa only [hAgent₃] using hnB))
  let σ₄ : Env := {σ₃ with out := [a.n]}
  have hWrite : Run B (.write (.var agentRegister)) σ₃ σ₄ 2 :=
    Run.write hAgentEval₃
  have hCorePre :
      σ₄.inp = fixedAgentProductInputWords (fixedInput a) ∧
      σ₄.vars agentRegister = a.n ∧ σ₄.vars successorRegister = a.n + 1 ∧
      σ₄.arrs "fe.reference.s" = List.replicate (a.n * a.m) 0 ∧
      σ₄.arrs "fe.reference.n" = List.replicate (a.n * a.m) 0 ∧
      σ₄.arrs "fe.reference.d" = List.replicate (a.n * a.m) 0 ∧
      (σ₄.arrs "fe.scaled.s").length = a.n * a.m ∧
      (σ₄.arrs "fe.scaled.n").length = a.n * a.m ∧
      (σ₄.arrs "fe.scaled.d").length = a.n * a.m := by
    simp [σ₄, σ₃, σ₂, σ₁, extent, fixedAgentPreprocessorExtent,
      initEnv, Env.setVar, agentRegister, successorRegister]
  obtain ⟨τ, hCoreRun, hOut, _, hMaximum⟩ := core_spec_with_max a σ₄ hCorePre
  have hWriteTail := hWrite.seq hCoreRun
  have hSuccessorTail := hSuccessor.seq hWriteTail
  have hReadTail := hRead.seq hSuccessorTail
  have hRun := hReset.seq hReadTail
  intro σ hInit
  subst σ
  refine ⟨τ, hRun.mono (by dsimp [runCost]; omega), ?_, hMaximum⟩
  simpa [σ₄, outputWords] using hOut


theorem program_spec (a : Input) :
    Spec (fixedAgentFullPreprocessorBase a.values)
      (fun σ => σ = initEnv (extent a) ((inputWords a).length :: inputWords a))
      program (fun _ τ => τ.out = outputWords a) (runCost a) := by
  intro σ hσ
  obtain ⟨τ,hRun,hOut,hMaximum⟩ := program_spec_with_max a σ hσ
  exact ⟨τ,hRun,hOut⟩

/-- The retained header and all staged words are literal, on the unchanged
positive large branch. Agent zero has no typed witness of this branch. -/
theorem outputWords_eq (a : Input) : outputWords a =
    a.n :: fixedAgentProductPreprocessorOutputWords a.positive ⟨0,a.positive⟩
      (⟨a.m,a.values⟩ : FixedAgentProductInput a.n) := rfl

end FairDivision.FE.UniformProductPreprocessorRAM
