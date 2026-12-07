import BalancedEF1fPO.Proofs.Shared.Pricing.VertexAllocationOracle
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicValuationRowsFP
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.StandardForm.IntegralUnitWelfare
import FairDivision.Computation.Optimization.Convexity.FewItems
import FairDivision.Finite.BalancedExistence

/-! The original public rational input with fewer items than agents is solved by unit-weight welfare. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace FairDivision.FE.MixedManna.ManuscriptFewItems
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open UniformLaxProgramFP BoundedLaxFieldsFP Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
abbrev W := List Bool
def plan : NaturalWordFrame.Plan := [.emitSlice (.literal 2) (.sub .length (.literal 2))]
noncomputable def prepare (z : W) := let n:=get 0 z; let m:=get 1 z
  let base:=pair (List.replicate n true) (pair (List.replicate m true) (pair [true]
    (pair (pair (rat 0) (rat 0)) (pair (emit (get 0) (fun _=>rat 1) z) (NaturalWordFrame.source plan z)))))
  pair base (pair [] (emit (get 1) (fun _=>rat 0) z))
noncomputable def solve : W→W := Interval.VertexAllocationOracle.ownerBits ∘ (prepare ∘ SpernerPublicValuationRowsFP.run)
theorem prepare_fp : prepare∈FP := by
  have z:=constFn_mem_FP (rat 0)
  have v:=NaturalWordFrame.source_mem_FP plan
  have w:=emit_fp (get_unary 0) (constFn_mem_FP (rat 1))
  have p:=emit_fp (get_unary 1) (constFn_mem_FP (rat 0))
  exact mem_FP_pair (mem_FP_pair (get_unary 0).mem_FP (mem_FP_pair (get_unary 1).mem_FP
    (mem_FP_pair (constFn_mem_FP _) (mem_FP_pair (mem_FP_pair z z) (mem_FP_pair w v)))))
    (mem_FP_pair (constFn_mem_FP _) p)
theorem solve_fp : solve∈FP := by
  unfold solve
  exact @mem_FP_comp (prepare ∘ SpernerPublicValuationRowsFP.run) Interval.VertexAllocationOracle.ownerBits
    (@mem_FP_comp SpernerPublicValuationRowsFP.run prepare SpernerPublicValuationRowsFP.run_mem_FP prepare_fp) Interval.VertexAllocationOracle.owner_fp
theorem prepare_exact {n m : ℕ} (hn : 0<n) (hm : 0 < m) (v : Fin n→Fin m→ℚ) :
    prepare (block ([n,m]++encodeRows v))=Interval.VertexInputs.input 0 1 v (fun _=>1) (fun _=>0) 0 := by
  let xs:=[n,m]++encodeRows v
  let z:=block xs
  have width : n*m≤xs.length := by simp only [xs,List.length_append,List.length_cons,List.length_nil,encodeRows_length,Nat.mul_assoc];omega
  have len := Lax109476Proofs.WordSolverSize.length_le_bitSize xs
  have bound : n*m≤z.length := by
    change n*m≤(BooleanWordCodecsTM2.encodeSymbols (Lax759944.BinaryWordEncoding.encode xs)).length
    rw [BooleanWordCodecsTM2.encodeSymbols_length]
    change n*m≤2*Lax759944.BinaryWordEncoding.bitSize xs;omega
  have nd : get 0 z=n := get_agrees 0 xs ((Nat.le_mul_of_pos_right n hm).trans bound)
  have md : get 1 z=m := get_agrees 1 xs ((Nat.le_mul_of_pos_left m hn).trans bound)
  have valid : NaturalWordFrame.Valid xs plan := by
    simp [plan,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval,xs] <;> omega
  have table : NaturalWordFrame.source plan z=block (encodeRows v) := by
    rw [show NaturalWordFrame.source plan z=block (NaturalWordFrame.output plan xs) from NaturalWordFrame.source_on_words plan xs valid]
    simp [plan,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval,xs]
  have weights := OptimalPrimalWordFP.emit_vector (get 0) (fun _=>rat 1) z (fun _ : Fin n=>1) nd (fun _=>rfl)
  have prices := OptimalPrimalWordFP.emit_vector (get 1) (fun _=>rat 0) z (fun _ : Fin m=>0) md (fun _=>rfl)
  change prepare z=_
  simp only [prepare,nd,md,weights,prices,table,Interval.VertexInputs.input,FoldedNativeInput.source]
  rfl
attribute [local irreducible] Interval.VertexAllocationOracle.ownerBits
theorem correct (a : SpernerPublicValuationRowsFP.Input) (hm : 0<a.m) (hfew : a.m<a.n) :
    ∃ A : Allocation a.n a.m, solve (SpernerPublicAllocationRelation.source a)=allocationBits A ∧
      IsBalanced A ∧ IsEF11 (additiveAsBundleValue (Interval.toReal a.values)) A ∧
      IsConstrainedFPO (Interval.toReal a.values) A ∧ (a.n∣a.m → IsSwapEF (Interval.toReal a.values) A) := by
  have hn : 0<a.n:=by omega
  have div : a.m/a.n=0:=Nat.div_eq_of_lt hfew
  have upper : upperSize a.n a.m=1:=by simp [upperSize,div,Nat.mod_eq_of_lt hfew,Nat.ne_of_gt hm]
  have bal (A : Allocation a.n a.m) : Interval.IntegralFeasible 0 1 A ↔ IsBalanced A := by
    constructor
    · intro h i
      obtain ⟨lo,hi⟩:=h i
      rw [div,upper]
      omega
    · intro h i
      have hc:=h i
      rw [div,upper] at hc
      constructor <;> omega
  obtain ⟨B,hB⟩:=exists_balanced_allocation a.n a.m hn
  obtain ⟨A,eq,feas,opt⟩:=Interval.VertexAllocationOracle.correct 0 0 (by decide) a.values (fun _=>1) (fun _=>0) 0
    (by norm_num) ⟨B,(bal B).2 hB⟩
  refine ⟨A,?_,(bal A).1 feas,balanced_ef11_of_items_lt_agents hfew _ _ ((bal A).1 feas),?_,?_⟩
  · have hr : SpernerPublicValuationRowsFP.run (SpernerPublicAllocationRelation.source a)=
        block ([a.n,a.m]++encodeRows a.values) := SpernerPublicValuationRowsFP.run_on_source a
    unfold solve
    simp only [Function.comp_apply]
    rw [hr,prepare_exact hn hm a.values]
    exact eq
  · apply FewItemsWelfare.score_max_fpo hn a.values A
    intro C hC
    have ho:=opt C ((bal C).2 hC)
    have real : (FewItemsWelfare.score a.values C : ℝ)≤(FewItemsWelfare.score a.values A : ℝ) := by
      simp only [FewItemsWelfare.score_cast_welfare]
      simp [Interval.score,weightedWelfare,fractionalValue_integral] at ho
      exact ho
    exact_mod_cast real
  · exact fun h=>False.elim ((not_le_of_gt hfew) (Nat.le_of_dvd hm h))
end FairDivision.FE.MixedManna.ManuscriptFewItems
