import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.StandardForm.IntegralSourceFields
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.AlgorithmQuotas
import ArithmeticPrograms.Rational.RationalWordOrderFP

/-! Unary-sized loop bounds obtained by clipping the two signed binary quotas at the item count. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.QuotaClipWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
abbrev W := List Bool
noncomputable def clip (m : W→ℕ) (q : W→W) (z : W) : ℕ := by
  classical exact (List.range (m z)).findIdx fun i=>decide (RationalWordOrderFP.le (q z) (FoldedWordLinear.natRat i))
theorem clip_unary {m : W→ℕ} {q : W→W} (hm : UnaryFn m) (hq : q∈FP) : UnaryFn (clip m q) := by
  classical
  have cmp:=RationalWordOrderFP.le_pred (mem_FP_comp Cobham.fstBlock_mem_FP hq) (FoldedWordLinear.nat_fp UnaryFn.index)
  exact (hm.find cmp).of_eq (by intro z; simp [clip,Function.comp_def])
theorem clip_eq {m : W→ℕ} {q : W→W} (z : W) (a : ℤ) (eq : q z=rat a) : clip m q z=min (m z) a.toNat := by
  classical
  simp only [clip,eq,FoldedWordLinear.nat_word,RationalWordOrderFP.le_exact]
  let k:=min (m z) a.toNat
  change _=k
  by_cases lt : k < m z
  · apply (List.findIdx_eq (by simpa using lt)).mpr
    constructor
    · simp only [List.getElem_range,decide_eq_true_eq]
      have e : k=a.toNat := by dsimp [k] at *; omega
      exact_mod_cast (by omega : a≤(k:ℤ))
    · intro i hi
      simp only [List.getElem_range,decide_eq_false_iff_not]
      exact_mod_cast (by dsimp [k] at hi; omega : ¬a≤(i:ℤ))
  · have e : k=(List.range (m z)).length := by simp only [List.length_range]; dsimp [k] at *; omega
    rw [e,List.findIdx_eq_length]
    intro i hi
    simp only [List.mem_range] at hi
    simp only [decide_eq_false_iff_not]
    exact_mod_cast (by dsimp [k] at lt; omega : ¬a≤(i:ℤ))
noncomputable def lower := clip IntegralSourceFields.items IntegralSourceFields.lower
noncomputable def upper := clip IntegralSourceFields.items IntegralSourceFields.upper
theorem fields : UnaryFn lower ∧ UnaryFn upper := by
  have hm : UnaryFn IntegralSourceFields.items:=(BoundedLaxFieldsFP.get_unary 1).comp InputReader.read_mem_FP
  exact ⟨clip_unary hm IntegralSourceFields.fields_fp.1,clip_unary hm IntegralSourceFields.fields_fp.2⟩
theorem quotas (I : IntegralInput) (hM : IntegralSourceFields.items I.word=I.m) :
    lower I.word=lowerQuota I.lo ∧ upper I.word=upperQuota I.m I.hi := by
  obtain ⟨l,h,_⟩:=IntegralSourceFields.fields_exact I.positive I.values (I.lo:ℚ) (I.hi:ℚ)
  have b : I.lo.toNat≤I.m := (Int.toNat_le.mpr I.admissible.1).trans (Nat.div_le_self _ _)
  exact ⟨(clip_eq I.word I.lo l).trans (by rw [hM,min_eq_right b]; rfl),
    (clip_eq I.word I.hi h).trans (by rw [hM]; rfl)⟩
end FairDivision.FE.MixedManna.Interval.QuotaClipWords
