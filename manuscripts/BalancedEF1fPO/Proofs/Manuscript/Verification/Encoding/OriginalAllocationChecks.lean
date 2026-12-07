import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Words.SpernerUniformBalanceTM2
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.PublicParetoTest
import ArithmeticPrograms.Machines.FPWordPredicates

/-! The direct joint test on the original valuation-and-owner file, including the conditional swap requirement. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.OriginalAllocationChecks
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime Interval.PublicParetoTest
abbrev W := List Bool
noncomputable def accept (q : W) := SpernerUniformBalanceTM2.flag q=[true] ∧
  QuantifiedFairness.bits q=[true] ∧ balanced q
def good {n m : ℕ} (v : Fin n→Fin m→ℚ) (A : Allocation n m) := IsBalanced A ∧
  IsEF11 (additiveAsBundleValue (fun i g=>(v i g:ℝ))) A ∧ IsConstrainedFPO (fun i g=>(v i g:ℝ)) A ∧
  (n∣m → IsSwapEF (fun i g=>(v i g:ℝ)) A)
theorem accept_pred : FPPred accept := by
  exact (FPWordPredicates.wordEq SpernerUniformBalanceTM2.flag_mem_FP (constFn_mem_FP [true])).and
    ((FPWordPredicates.wordEq QuantifiedFairness.bits_mem_FP (constFn_mem_FP [true])).and balanced_pred)
theorem correct {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n→Fin m→ℚ) (A : Allocation n m) :
    accept (file v A) ↔ good v A := by
  let a : SpernerUniformBalanceTM2.Input := ⟨n,m,hn,hm,v,A⟩
  let b : QuantifiedFairness.Input := ⟨⟨n,m,hn,v,A⟩,hm⟩
  have hb : SpernerUniformBalanceTM2.flag (file v A)=[SpernerUniformBalanceTM2.balanced a] :=
    SpernerUniformBalanceTM2.flag_on_input a
  have hf := QuantifiedFairness.bits_correct b
  change QuantifiedFairness.bits (file v A)=[true] ↔ _ at hf
  rw [accept,hb,List.cons.injEq,eq_self,and_true,SpernerUniformBalanceTM2.balanced_iff,hf,balanced_agrees hn]
  change (IsBalanced A ∧ (_ ∧ _) ∧ _) ↔ IsBalanced A ∧ _ ∧ _ ∧ _
  tauto
end FairDivision.FE.MixedManna.OriginalAllocationChecks
