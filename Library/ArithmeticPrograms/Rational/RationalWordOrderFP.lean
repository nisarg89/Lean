import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP
import ArithmeticPrograms.Rational.RationalWordOpsFP
import ArithmeticPrograms.Rational.RationalWordInputsFP

/-! Compare exact rational words and form the ratio of two physically unary-bounded natural counts. -/
set_option autoImplicit false
namespace FairDivision.Optimization.RationalWordOrderFP
open Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
open Lax109476.RationalEncoding Lax759944.BinaryWordEncoding BooleanWordCodecsTM2
abbrev W := List Bool
noncomputable def nonneg (w : W) := get 0 w=0
noncomputable def positive (w : W) := ¬ nonneg (run .sub (rat 0) w)
noncomputable def le (v w : W) := nonneg (run .sub w v)
theorem nonneg_pred : FPPred nonneg := by
  exact FPPred.eq (get_unary 0) (UnaryFn.const 0)
theorem nonneg_exact (q : ℚ) : nonneg (rat q) ↔ 0≤q := by
  have h : (encodeRational q).getD 0 0≤(rat q).length := by
    simp [rat,block,encodeSymbols_length,encode,encodeRational,encodeNat]
    split_ifs <;> simp <;> omega
  have e := get_agrees 0 (encodeRational q) h
  change get 0 (encodeSymbols (encode (encodeRational q)))=0 ↔ 0≤q
  rw [e]
  change ((if q.num<0 then (1:ℕ) else 0)=0) ↔ 0≤q
  rw [←Rat.num_nonneg]
  by_cases neg : q.num<0
  · rw [if_pos neg]
    exact iff_of_false (by decide) (not_le_of_gt neg)
  · rw [if_neg neg]
    exact iff_of_true rfl (le_of_not_gt neg)
theorem positive_pred : FPPred positive := by
  exact (nonneg_pred.comp (run_mem_FP .sub (constFn_mem_FP (rat 0)) id_mem_FP)).not
theorem positive_exact (q : ℚ) : positive (rat q) ↔ 0<q := by
  rw [positive,run_rat]
  simp [Op.eval,nonneg_exact]
theorem le_pred {a b : W→W} (ha : a∈FP) (hb : b∈FP) : FPPred (fun z=>le (a z) (b z)) := by
  exact nonneg_pred.comp (run_mem_FP .sub hb ha)
theorem le_exact (a b : ℚ) : le (rat a) (rat b) ↔ a≤b := by
  rw [le,run_rat,nonneg_exact]
  simp [Op.eval]
def inverseNat (n : ℕ) := field 0++field 1++field n
theorem inverse_fp {n : W→ℕ} (hn : UnaryFn n) : (fun z=>inverseNat (n z))∈FP := by
  exact Cobham.appendFn_mem_FP (constFn_mem_FP _) (field_fp hn)
theorem inverse_exact {n : ℕ} (hn : 0<n) : inverseNat n=rat ((n:ℚ)⁻¹) := by
  have hnum : ((n:ℚ)⁻¹).num=1 := by
    rw [Rat.inv_natCast_num,Int.sign_eq_one_iff_pos]
    exact_mod_cast hn
  have code : encodeRational ((n:ℚ)⁻¹)=[0,1,n] := by
    simp [encodeRational,hnum,Rat.inv_natCast_den_of_pos hn]
  simp [inverseNat,rat,code,block,field,encodeSymbols,encode,List.flatMap_append]
end FairDivision.Optimization.RationalWordOrderFP
