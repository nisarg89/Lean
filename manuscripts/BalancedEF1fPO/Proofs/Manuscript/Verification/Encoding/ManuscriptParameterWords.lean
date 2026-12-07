import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Geometry.SpernerRetainedCommonGuarantees
import ArithmeticPrograms.Rational.RationalWordFormulaFP

/-! Exact fixed formulas for the manuscript's affine weights and regularization. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.ManuscriptParameterWords
open FairDivision.Optimization Complexity RationalWordOpsFP
open SpernerUniformIntegerPreprocessRAM SpernerRetainedCommonGuarantees
open RationalWordFormulaFP (Expr)

abbrev W := List Bool
inductive Field | agents | items | quota | predecessor | value | gap
abbrev F := Expr Field

local instance : Add F := ⟨.add⟩
local instance : Mul F := ⟨.mul⟩
local instance : Div F := ⟨fun a b => .mul a (.inv b)⟩
local instance (a : ℕ) : OfNat F a := ⟨.lit a⟩

private def ni : F := .var .agents
private def mi : F := .var .items
private def qi : F := .var .quota
private def pi : F := .var .predecessor
private def vi : F := .var .value
private def di : F := .var .gap
private def gamma : F := .lit membershipGamma
private def M : F := 4 * vi + 1

def rho : F := gamma / (4 * ni * (gamma + 2 * (qi + 2) * vi + pi * (2 * (qi + 1) * vi)))
def delta : F := .min (rho / 32) (.min (gamma / (8 * ni * (ni + 3))) (rho / (4 * di)))
def lam : F := delta / (2 * ((ni + mi) * (M * M)))
def eps : F := delta / (2 * (ni * M * (qi + 1) * (qi + 2)))

def value (a : Case) : Field → ℚ
  | .agents => n a
  | .items => a.m
  | .quota => (a.m / n a : ℕ)
  | .predecessor => (n a - 1 : ℕ)
  | .value => V a
  | .gap => D a

theorem physical (get : Field → W → W) (h : ∀ i, get i ∈ FP) (f : F) :
    RationalWordFormulaFP.word get f ∈ FP := RationalWordFormulaFP.poly get h f

theorem exact (a : Case) (z : W) (get : Field → W → W) (h : ∀ i, get i z = rat (value a i)) :
    RationalWordFormulaFP.word get rho z = rat (SpernerRetainedCommonGuarantees.rho a) ∧
    RationalWordFormulaFP.word get delta z = rat (SpernerRetainedCommonGuarantees.delta a) ∧
    RationalWordFormulaFP.word get lam z = rat (SpernerRetainedCommonGuarantees.lam a) ∧
    RationalWordFormulaFP.word get eps z = rat (SpernerRetainedCommonGuarantees.eps a) := by
  let ev := RationalWordFormulaFP.eval (value a)
  have spell (f : F) : RationalWordFormulaFP.word get f z = rat (ev f) :=
    RationalWordFormulaFP.correct get (value a) f z h
  have add (f g : F) : ev (f + g) = ev f + ev g := rfl
  have mul (f g : F) : ev (f * g) = ev f * ev g := rfl
  have div (f g : F) : ev (f / g) = ev f / ev g := by
    change ev f * (ev g)⁻¹ = _
    rw [div_eq_mul_inv]
  have lit (k : ℕ) : ev (OfNat.ofNat k) = k := rfl
  have smaller (f g : F) : ev (Expr.min f g) = min (ev f) (ev g) := rfl
  have gn : ev ni = n a := rfl
  have gm : ev mi = a.m := rfl
  have gq : ev qi = (a.m / n a : ℕ) := rfl
  have gp : ev pi = (n a - 1 : ℕ) := rfl
  have gv : ev vi = V a := rfl
  have gd : ev di = D a := rfl
  have gg : ev gamma = membershipGamma := rfl
  have boxWord : ev M = 4 * (V a : ℚ) + 1 := by simp [M, add, mul, lit, gv]
  have rhoWord : ev rho = SpernerRetainedCommonGuarantees.rho a := by
    simp [rho, div, mul, add, lit, gg, gn, gq, gp, gv, SpernerRetainedCommonGuarantees.rho,
      SpernerActualManuscriptColoring.rho, SpernerActualManuscriptColoring.residualBound,
      SpernerActualManuscriptColoring.bundleBound, SpernerUniformIntegerPreprocessRAM.instance, n, membershipRho]
  have deltaWord : ev delta = SpernerRetainedCommonGuarantees.delta a := by
    simp [delta, smaller, div, mul, add, lit, gg, gn, gd, rhoWord,
      SpernerRetainedCommonGuarantees.delta, SpernerRetainedCommonGuarantees.rho,
      SpernerActualManuscriptColoring.delta, SpernerUniformIntegerPreprocessRAM.instance, n, membershipDelta]
  have lambdaWord : ev lam = SpernerRetainedCommonGuarantees.lam a := by
    simp [lam, div, mul, add, lit, gn, gm, deltaWord, boxWord, SpernerRetainedCommonGuarantees.lam,
      SpernerRetainedCommonGuarantees.delta, SpernerActualManuscriptColoring.lam, SpernerSlotScoreParameterRAM.dualSquareBound,
      SpernerUniformIntegerPreprocessRAM.instance, n, pow_two]
  have epsWord : ev eps = SpernerRetainedCommonGuarantees.eps a := by
    simp [eps, div, mul, add, lit, gn, gq, deltaWord, boxWord, SpernerRetainedCommonGuarantees.eps,
      SpernerRetainedCommonGuarantees.delta, SpernerActualManuscriptColoring.eps, SpernerActualManuscriptColoring.prefixBound,
      SpernerUniformIntegerPreprocessRAM.instance, SpernerSlotScoreParameterRAM.rationalPricePrefixBound_closed, n]
  exact ⟨(spell rho).trans (congrArg rat rhoWord), (spell delta).trans (congrArg rat deltaWord),
    (spell lam).trans (congrArg rat lambdaWord), (spell eps).trans (congrArg rat epsWord)⟩


end FairDivision.FE.MixedManna.ManuscriptParameterWords
