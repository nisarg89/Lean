import ArithmeticPrograms.Rational.RationalWordFieldFP

/-! Compilation of fixed signed rational field formulas for exact binary-word evaluation. -/
set_option autoImplicit false
namespace FairDivision.Optimization.RationalWordFormulaFP
open Complexity Complexity.Tactic.PolyTime RationalWordOpsFP RationalWordFieldFP RationalWordOrderFP
abbrev W := List Bool
inductive Expr (α : Type) where
  | var (x : α)
  | lit (q : ℚ)
  | add (p q : Expr α)
  | sub (p q : Expr α)
  | mul (p q : Expr α)
  | inv (p : Expr α)
  | min (p q : Expr α)
noncomputable def inv (z : W) : W := by
  classical
  exact if RationalWordOrderFP.positive z then inverse z else if RationalWordOrderFP.positive (run .sub (rat 0) z) then run .sub (rat 0) (inverse (run .sub (rat 0) z)) else rat 0
def eval {α : Type} (f : α → ℚ) : Expr α → ℚ
  | .var x=>f x | .lit q=>q | .add a b=>eval f a+eval f b | .sub a b=>eval f a-eval f b
  | .mul a b=>eval f a*eval f b | .inv a=>(eval f a)⁻¹ | .min a b=>Min.min (eval f a) (eval f b)
noncomputable def word {α : Type} (f : α → W → W) : Expr α → W → W
  | .var x=>f x | .lit q=>fun _=>rat q | .add a b=>fun z=>run .add (word f a z) (word f b z)
  | .sub a b=>fun z=>run .sub (word f a z) (word f b z) | .mul a b=>fun z=>run .mul (word f a z) (word f b z)
  | .inv a=>fun z=>inv (word f a z) | .min a b=>fun z=>smaller (word f a z) (word f b z)
theorem poly {α : Type} (f : α→W→W) (hf : ∀i,f i∈FP) (e : Expr α) : word f e∈FP := by
  have inv_fp {a : W→W} (ha : a∈FP) : (fun z=>inv (a z))∈FP := by
    classical
    have neg:=run_mem_FP .sub (constFn_mem_FP (rat 0)) ha
    exact (positive_pred.comp ha).ite_mem_FP (mem_FP_comp (g:=inverse) ha physical.1)
      ((positive_pred.comp neg).ite_mem_FP (run_mem_FP .sub (constFn_mem_FP _) (mem_FP_comp (g:=inverse) neg physical.1)) (constFn_mem_FP _))
  induction e with
  | var x=>exact hf x
  | lit q=>exact constFn_mem_FP _
  | add a b ha hb=>exact run_mem_FP .add ha hb
  | sub a b ha hb=>exact run_mem_FP .sub ha hb
  | mul a b ha hb=>exact run_mem_FP .mul ha hb
  | inv a ha=>exact inv_fp ha
  | min a b ha hb=>exact minimum_fp ha hb
theorem correct {α : Type} (f : α→W→W) (v : α→ℚ) (e : Expr α) (z : W) (h : ∀i,f i z=rat (v i)) :
    word f e z=rat (eval v e) := by
  have hi (q : ℚ) : inv (rat q)=rat q⁻¹ := by
    classical
    rcases lt_trichotomy q 0 with neg|rfl|pos
    · have hn:0 < -q:=neg_pos.mpr neg
      simp [inv,positive_exact,run_rat,Op.eval,not_lt.mpr neg.le,hn,inverse_pos _ hn]
    · simp [inv,positive_exact,run_rat,Op.eval]
    · simp [inv,positive_exact,pos,inverse_pos _ pos]
  induction e with
  | var x=>exact h x
  | lit q=>rfl
  | add a b ha hb=>simp [word,eval,ha,hb,run_rat,Op.eval]
  | sub a b ha hb=>simp [word,eval,ha,hb,run_rat,Op.eval]
  | mul a b ha hb=>simp [word,eval,ha,hb,run_rat,Op.eval]
  | inv a ha=>simp [word,eval,ha,hi]
  | min a b ha hb=>simp [word,eval,ha,hb,minimum_exact]
end FairDivision.Optimization.RationalWordFormulaFP
