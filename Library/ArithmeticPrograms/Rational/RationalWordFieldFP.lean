import ArithmeticPrograms.Rational.RationalWordOrderFP

/-! Rational field rearrangements for the canonical interleaved solver spelling. -/
set_option autoImplicit false
namespace FairDivision.Optimization.RationalWordFieldFP
open Complexity Complexity.Tactic.PolyTime RationalWordOpsFP NaturalWordFrame
open Lax109476.RationalEncoding
abbrev W := List Bool
private def invPlan : Plan := [.emitWord (.literal 0),.emitWord (.cell 2),.emitWord (.cell 1)]
private def denPlan : Plan := [.emitWord (.literal 0),.emitWord (.cell 2),.emitWord (.literal 1)]
noncomputable def inverse := NaturalWordFrame.source invPlan
noncomputable def denominator := NaturalWordFrame.source denPlan
noncomputable def smaller (a b : W) := by classical exact if RationalWordOrderFP.le a b then a else b
theorem physical : inverse∈FP ∧ denominator∈FP := by
  exact ⟨source_mem_FP invPlan,source_mem_FP denPlan⟩
theorem minimum_fp {a b : W→W} (ha:a∈FP) (hb:b∈FP) : (fun z=>smaller (a z) (b z))∈FP := by
  classical
  exact (RationalWordOrderFP.le_pred ha hb).ite_mem_FP ha hb
theorem inverse_pos (a : ℚ) (h : 0<a) : inverse (rat a)=rat a⁻¹ := by
  have hn : 0 < a.num := Rat.num_pos.mpr h
  have hd : (0:ℤ) < a.den:=by exact_mod_cast a.den_pos
  have eq:=source_on_words invPlan (encodeRational a) (by simp [invPlan,Valid,Piece.Valid,encodeRational])
  refine eq.trans (congrArg block ?_)
  simp [invPlan,output,Piece.output,Expr.eval,encodeRational,Rat.num_inv,Rat.den_inv_of_ne_zero h.ne',
    Int.sign_eq_one_of_pos hn,show ¬a.num<0 by omega,show ¬(a.den:ℤ)<0 by omega]
theorem denominator_exact (a : ℚ) : denominator (rat a)=rat (a.den:ℚ) := by
  have eq:=source_on_words denPlan (encodeRational a) (by simp [denPlan,Valid,Piece.Valid,encodeRational])
  refine eq.trans (congrArg block ?_)
  simp [denPlan,output,Piece.output,Expr.eval,encodeRational,show ¬(a.den:ℤ)<0 by omega]
theorem minimum_exact (a b : ℚ) : smaller (rat a) (rat b)=rat (min a b) := by
  classical
  simp only [smaller,RationalWordOrderFP.le_exact]
  by_cases h:a≤b <;> simp [h,min_def]
end FairDivision.Optimization.RationalWordFieldFP
