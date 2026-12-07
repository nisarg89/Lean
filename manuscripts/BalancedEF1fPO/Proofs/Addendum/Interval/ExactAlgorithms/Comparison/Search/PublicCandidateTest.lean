import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.PublicParetoTest
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.SignedCapacityTest
import BalancedEF1fPO.Proofs.Addendum.Interval.Existence

/-! A complete polynomial-time interval-allocation verifier on a canonical valued owner file. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.PublicCandidateTest
open Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
abbrev W := List Bool
noncomputable def valid (z : W) : Prop :=
  get 1 (pairSnd z)=0 ∨
  SignedCapacityTest.accept (PublicParetoTest.prepare z) ∧
  QuantifiedFairness.modePass 0 (pairSnd z) ∧ PublicParetoTest.test z

theorem valid_pred : FPPred valid := by
  have f:=Cobham.sndBlock_mem_FP
  have n:=(get_unary 0).comp f
  have m:=(get_unary 1).comp f
  have h : PublicParetoTest.prepare∈FP := mem_FP_pair (mem_FP_pair n.mem_FP m.mem_FP)
    (mem_FP_pair Cobham.fstBlock_mem_FP (mem_FP_pair (mem_FP_comp f (NaturalWordFrame.source_mem_FP PublicParetoTest.valuePlan))
      (mem_FP_comp f (NaturalWordFrame.source_mem_FP PublicParetoTest.ownerPlan))))
  exact (FPPred.eq m (UnaryFn.const 0)).or ((SignedCapacityTest.accept_pred.comp h).and
    (((QuantifiedFairness.mode_pred 0).comp f).and PublicParetoTest.test_pred))
theorem valid_agrees {n m : ℕ} (hn : 0<n) (lo hi : ℤ) (ha : Admissible n m lo hi)
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    valid (pair (pair (rat lo) (rat hi)) (PublicParetoTest.file v A)) ↔
      IntegralSolution lo hi (Interval.toReal v) A := by
  let file:=PublicParetoTest.file v A
  let z:=pair (pair (rat (lo:ℚ)) (rat (hi:ℚ))) file
  have d:=PublicParetoTest.file_dimensions hn v A
  by_cases hm : m=0
  · subst m
    obtain ⟨B,hB⟩ := commonBounds_exists hn lo hi ha (Interval.toReal v)
    have eq : B=A := Subsingleton.elim _ _
    have hA : IntegralSolution lo hi (Interval.toReal v) A := eq ▸ hB
    simp [valid,hA,d.1]
  · have hp := Nat.pos_of_ne_zero hm
    have spl:=PublicParetoTest.split_file v A
    have prep : PublicParetoTest.prepare z=ParetoImprovementWords.source lo hi v A := by
      simp [z,file,PublicParetoTest.prepare,d.1,d.2 hp,spl.1,spl.2,ParetoImprovementWords.source]
    let a : QuantifiedFairness.Input:=⟨⟨n,m,hn,v,A⟩,hp⟩
    have fair : QuantifiedFairness.modePass 0 file ↔ IsEF11 (additiveAsBundleValue (Interval.toReal v)) A :=
      (QuantifiedFairness.mode_on_input 0 a).trans (SpernerDirectFairness.ef11_iff a.1).symm
    have opt := PublicParetoTest.test_agrees hn (lo:ℚ) hi v A
    change valid z ↔ _
    unfold valid
    rw [prep,SignedCapacityTest.correct]
    have snd : pairSnd z=file := by simp [z]
    rw [snd,fair,show get 1 file=m from d.1]
    simpa only [z,file,hm,false_or,opt,Rat.cast_intCast,IntegralSolution]
end FairDivision.FE.MixedManna.Interval.PublicCandidateTest
