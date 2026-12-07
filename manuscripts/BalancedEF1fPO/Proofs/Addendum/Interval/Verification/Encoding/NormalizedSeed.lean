import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.SourceProfile
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.QuotaClipWords
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ProductTableWords
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.ParameterFormula
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexInputs
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScalingEquivalences

/-! All positive-dimensional signed integral inputs are normalized by the actual binary preprocessor. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace FairDivision.FE.MixedManna.Interval.NormalizedSeed
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
open Lax109476Proofs.WordDecoding
abbrev W := List Bool
private def bank : NaturalWordFrame.Plan := [.emitSlice (.literal 2) (.sub .length (.literal 2))]
noncomputable def data := ProductTableWords.output ∘ SourceProfile.raw
noncomputable def make (z : W) :=
  let q:=data z
  let P:=pair (pair (List.replicate (get 0 q) true) (List.replicate (get 1 q) true))
    (pair (List.replicate (QuotaClipWords.upper z) true) (VertexInputs.big q.length))
  pair P (pair (List.replicate (QuotaClipWords.lower z) true) (NaturalWordFrame.source bank q))
def input (I : IntegralInput) := SourceProfile.input I.positive I.values
def a (I : IntegralInput) := ProductTableWords.scaled (input I)
def V (I : IntegralInput) := ComparisonRawInput.V (a I)
def X {n m:ℕ} (L H V : ℕ) (v:Fin n→Fin m→ℚ) :=
  pair (ParameterInputs.source n m H V) (pair (List.replicate L true) (block (encodeRows v)))
theorem make_fp : make∈FP := by
  have d : data∈FP:=mem_FP_comp SourceProfile.raw_fp ProductTableWords.physical.2
  have pairDim:=mem_FP_pair ((get_unary 0).comp d).mem_FP ((get_unary 1).comp d).mem_FP
  have par:=mem_FP_pair pairDim (mem_FP_pair QuotaClipWords.fields.2.mem_FP (VertexInputs.big_fp (UnaryFn.length d)))
  exact mem_FP_pair par (mem_FP_pair QuotaClipWords.fields.1.mem_FP (mem_FP_comp d (NaturalWordFrame.source_mem_FP bank)))
theorem exact_seed (I : IntegralInput) (hm : 0<I.m) :
    make I.word=X (lowerQuota I.lo) (upperQuota I.m I.hi) (V I) (fixedAgentProductScaledValues I.values) := by
  let a':=a I
  let q:=ComparisonRawInput.raw a'
  have ineq : SourceProfile.raw I.word=ComparisonRawInput.raw (input I):=SourceProfile.raw_exact I.positive I.values I.lo I.hi
  have eq : data I.word=q:=by rw [data,Function.comp_apply,ineq]; exact (ProductTableWords.correct (input I) hm).2
  obtain ⟨n,m⟩:=ComparisonRawInput.dims a' hm
  obtain ⟨l,h⟩:=QuotaClipWords.quotas I (SourceProfile.m_exact I.positive I.values _ _)
  let xs:=encodeRows (fixedAgentProductScaledValues I.values)
  have bank' : NaturalWordFrame.source bank q=block xs:=by
    have hframe:=NaturalWordFrame.source_on_words bank ([I.n,I.m]++xs) (by
      simp [bank,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval]; omega)
    change NaturalWordFrame.source bank (block ([I.n,I.m]++xs))=_
    apply hframe.trans
    apply congrArg block
    simp [bank,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval]
  have big : VertexInputs.big q.length=rat (V I):=by rw [VertexInputs.big_exact]; simp [V,ComparisonRawInput.V,q,a']
  change make I.word=X _ _ _ _
  simp only [make,eq,show get 0 q=I.n from n,show get 1 q=I.m from m,l,h,bank',big]
  rfl
theorem integer_bound (I : IntegralInput) : 1≤V I ∧ ∀i g,(fixedAgentProductIntegerValues I.values i g).natAbs≤V I := by
  refine ⟨Nat.one_le_pow _ _ (by decide),?_⟩
  intro i g
  have b:=(ComparisonRawInput.radius_bounds (a I)).1 i g
  change |(fixedAgentProductScaledValues I.values i g:ℝ)|≤(V I:ℝ) at b
  rw [fixedAgentProductScaledValues_eq_integer] at b
  rw [←Nat.cast_le (α:=ℤ),Int.natCast_natAbs]; exact_mod_cast b
theorem solution {n m:ℕ} (lo hi:ℤ) (v:Fin n→Fin m→ℚ) (A:Allocation n m) :
    IntegralSolution lo hi (fun i g=>(fixedAgentProductIntegerValues v i g:ℝ)) A ↔ IntegralSolution lo hi (toReal v) A := by
  have hd:(0:ℝ)<fixedAgentProductDenominator v:=by exact_mod_cast fixedAgentProductDenominator_pos v
  have eq : (fun i g=>(fixedAgentProductIntegerValues v i g:ℝ))=toReal (fixedAgentProductScaledValues v):=by
    funext i g; simp [toReal,fixedAgentProductScaledValues_eq_integer]
  rw [eq]
  have fv (x : Fin n→Fin m→ℝ) (i:Fin n) : fractionalValue (toReal (fixedAgentProductScaledValues v)) x i=
      (fixedAgentProductDenominator v:ℝ)*fractionalValue (toReal v) x i:=by
    simp [fractionalValue,toReal,fixedAgentProductScaledValues,mul_left_comm,mul_assoc,Finset.mul_sum]
  have same : ParetoOptimal lo hi (toReal (fixedAgentProductScaledValues v)) (integralFractional A) ↔
      ParetoOptimal lo hi (toReal v) (integralFractional A) := by
    simp only [ParetoOptimal,fv,mul_le_mul_iff_right₀ hd,mul_lt_mul_iff_right₀ hd]
  exact and_congr_right (fun _=>and_congr (fixedAgentProductScaled_ef11_iff v A) same)
end FairDivision.FE.MixedManna.Interval.NormalizedSeed
