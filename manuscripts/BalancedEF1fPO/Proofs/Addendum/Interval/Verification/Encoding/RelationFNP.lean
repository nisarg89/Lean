import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.SearchRelation
import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.StandardForm.IntegralSourceFields
import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.PublicCandidateTest
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicOwnerGuards
import Complexitylib.Classes.FNP.Defs
import Complexitylib.Classes.P.DecisionFn

/-! Polynomial verification of the exact interval search relation on all raw bitstrings. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace FairDivision.FE.MixedManna.Interval.RelationFNP
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
abbrev W := List Bool
def ownerInput (z : W) := pair (InputReader.initial (pairFst z)) (pairSnd z)
noncomputable def candidateInput (z : W) :=
  pair (pair (IntegralSourceFields.lower (pairFst z)) (IntegralSourceFields.upper (pairFst z)))
    (SpernerPublicFNP.ownerRows (ownerInput z))
noncomputable def inner (z : W) : Prop := SpernerPublicFNP.ownerValid (ownerInput z) ∧
  PublicCandidateTest.valid (candidateInput z)
noncomputable def verdict (z : W) : Prop := (IntegralSourceFields.valid (pairFst z) ∧ inner z) ∨
  (¬ IntegralSourceFields.valid (pairFst z) ∧ pairSnd z=[])
noncomputable def paired (z : W) : Prop := z=pair (pairFst z) (pairSnd z) ∧ verdict z
theorem inner_pred : FPPred inner := by
  have src:=Cobham.fstBlock_mem_FP
  have init : InputReader.initial∈FP := take_mem_FP id_mem_FP ((UnaryFn.length id_mem_FP).sub
    (UnaryFn.length SpernerPublicInputValidation.finalSuffix_mem_FP))
  have op : ownerInput∈FP := mem_FP_pair (mem_FP_comp (g:=InputReader.initial) src init) Cobham.sndBlock_mem_FP
  have cp : candidateInput∈FP := mem_FP_pair (mem_FP_pair (mem_FP_comp (g:=IntegralSourceFields.lower) src IntegralSourceFields.fields_fp.1)
    (mem_FP_comp (g:=IntegralSourceFields.upper) src IntegralSourceFields.fields_fp.2)) (mem_FP_comp (g:=SpernerPublicFNP.ownerRows) op SpernerPublicFNP.ownerRows_mem_FP)
  exact (SpernerPublicFNP.ownerValid_pred.comp op).and (PublicCandidateTest.valid_pred.comp cp)
theorem inner_correct (I : IntegralInput) (y : W) : inner (pair I.word y) ↔
    ∃ A : Allocation I.n I.m, y=allocationBits A ∧ IntegralSolution I.lo I.hi (Interval.toReal I.values) A := by
  let a : SpernerPublicAllocationRelation.Instance:=⟨I.n,I.m,I.positive,I.values⟩
  have init := (InputSyntax.normalized I.positive I.values (I.lo:ℚ) I.hi).1
  have frame (y : W) : ownerInput (pair I.word y)=pair (SpernerPublicAllocationRelation.source a) y := by
    simp [ownerInput,IntegralInput.word,init,a,SpernerPublicAllocationRelation.source]
  have guard:=SpernerPublicFNP.ownerValid_on_source a y
  have test (A : Allocation I.n I.m) : PublicCandidateTest.valid (candidateInput (pair I.word (allocationBits A))) ↔
      IntegralSolution I.lo I.hi (Interval.toReal I.values) A := by
    obtain ⟨l,h,_,_⟩ := IntegralSourceFields.fields_exact I.positive I.values (I.lo:ℚ) I.hi
    have out:=SpernerPublicFNP.ownerRows_on_code a A
    change IntegralSourceFields.lower I.word=rat (I.lo:ℚ) at l
    change IntegralSourceFields.upper I.word=rat (I.hi:ℚ) at h
    have eq : candidateInput (pair I.word (allocationBits A))=
        pair (pair (rat (I.lo:ℚ)) (rat (I.hi:ℚ))) (PublicParetoTest.file I.values A) := by
      rw [candidateInput,pairFst_pair,l,h,frame,out]
      rfl
    rw [eq]
    exact PublicCandidateTest.valid_agrees I.positive I.lo I.hi I.admissible I.values A
  constructor
  · rintro ⟨ho,hv⟩
    rw [frame] at ho
    obtain ⟨A,ey⟩:=guard.mp ho
    subst y; exact ⟨A,rfl,(test A).mp hv⟩
  · rintro ⟨A,rfl,hA⟩
    exact ⟨(frame _).symm ▸ (SpernerPublicFNP.ownerValid_on_source a _).mpr ⟨A,rfl⟩,(test A).mpr hA⟩
theorem verdict_correct (x y : W) : verdict (pair x y) ↔ intervalRelation x y := by
  simp only [verdict,pairFst_pair,pairSnd_pair,IntegralSourceFields.valid_iff]
  constructor
  · rintro (⟨⟨I,rfl⟩,yes⟩|bad)
    · obtain ⟨A,e,ok⟩ := (inner_correct I y).mp yes
      exact Or.inl ⟨I,A,rfl,e,ok⟩
    · exact Or.inr bad
  · rintro (⟨I,A,rfl,e,ok⟩|bad)
    · exact Or.inl ⟨⟨I,rfl⟩,(inner_correct I y).mpr ⟨A,e,ok⟩⟩
    · exact Or.inr bad
theorem relation_mem_FNP (h : FPPred (fun z => (SpernerPublicAllocationRelation.decode z).isSome)) :
    intervalRelation ∈ FNP := by
  have balance : PolyBalanced intervalRelation := by
    refine ⟨Polynomial.X,?_⟩
    rintro x y (⟨I,A,rfl,rfl,_⟩|⟨_,rfl⟩)
    · have base := allocationBits_length_le_rationalInstanceBits I.values A
      simp only [Polynomial.eval_X,IntegralInput.word,inputBits,List.length_append]
      omega
    · simp
  have gv := (IntegralSourceFields.valid_pred h).comp Cobham.fstBlock_mem_FP
  have ver : FPPred verdict := (gv.and inner_pred).or (gv.not.and (FPWordPredicates.wordEq Cobham.sndBlock_mem_FP (constFn_mem_FP [])))
  have pp : FPPred paired := (FPWordPredicates.wordEq id_mem_FP (mem_FP_pair Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP)).and ver
  have agree (z : W) : paired z ↔ z∈pairLang intervalRelation := by
    constructor
    · rintro ⟨e,v⟩
      refine ⟨pairFst z,pairSnd z,e,(verdict_correct _ _).mp ?_⟩
      simpa only [←e] using v
    · rintro ⟨x,y,rfl,yes⟩; exact ⟨by simp,(verdict_correct x y).mpr yes⟩
  classical
  let decision := fun z => if paired z then [true] else [false]
  have fp : decision∈FP := pp.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [false])
  refine ⟨balance,mem_P_of_decisionFn fp ?_⟩
  intro z
  rw [←agree]
  by_cases hp : paired z <;> simp [decision,hp]
end FairDivision.FE.MixedManna.Interval.RelationFNP
