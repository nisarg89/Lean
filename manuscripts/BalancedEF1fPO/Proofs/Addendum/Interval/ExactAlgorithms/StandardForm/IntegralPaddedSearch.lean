import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Witnesses.SparseIntervalProfile
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.SampleOwnerBytes
import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.PublicCandidateTest
import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.PublicSearchClock
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.DegenerateWords
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicOwnerGuards
import FairDivision.Computation.Optimization.Convexity.BoundedCandidateSearchFP

/-! Enumerate perturbed faces and sparse owner overrides, checking all outcomes on the original interval input. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace FairDivision.FE.MixedManna.Interval.IntegralPaddedSearch
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open UniformLaxProgramFP BoundedLaxFieldsFP
abbrev W := List Bool

noncomputable def source := PublicBudgetWire.unpack
noncomputable def perturb (z : W) := SparseIntervalProfile.emit (pair (source z) z)
noncomputable def n := get 0 ∘ (SourceProfile.raw ∘ source)
noncomputable def m := get 1 ∘ (InputReader.read ∘ source)
noncomputable def ownerChoices (z : W) := min (IntervalCandidateBudget.owners (n z) (m z)) z.length
noncomputable def attempts (z : W) :=
  min (IntervalCandidateBudget.faces (n z) (m z)) z.length * ownerChoices z
noncomputable def candidateProfile := perturb ∘ pairFst
noncomputable def candidateFace (x : W) :=
  child (candidateProfile x) ((pairSnd x).length / ownerChoices (pairFst x))
noncomputable def candidateSample := FaceSampleWords.sample ∘ candidateFace
noncomputable def candidateInput (x : W) :=
  child (pair (candidateProfile x) (candidateSample x)) ((pairSnd x).length % ownerChoices (pairFst x))
noncomputable def candidate := SampleOwnerBytes.output ∘ candidateInput

private theorem candidate_child (z : W) (i : ℕ) : candidate (child z i)=
    SampleOwnerBytes.output (child (pair (perturb z)
      (FaceSampleWords.sample (child (perturb z) (i/ownerChoices z)))) (i%ownerChoices z)) := by
  simp only [candidate,candidateInput,candidateSample,candidateFace,candidateProfile,Function.comp_apply,
    child,pairFst_pair,pairSnd_pair,List.length_replicate]

noncomputable def checkSource := source ∘ pairFst
noncomputable def ownerInitial := InputReader.initial ∘ checkSource
noncomputable def ownerRequest (x : W) := pair (ownerInitial x) (candidate x)
noncomputable def quotaRequest (x : W) :=
  pair (IntegralSourceFields.lower (checkSource x)) (IntegralSourceFields.upper (checkSource x))
noncomputable def verificationRequest (x : W) :=
  pair (quotaRequest x) (SpernerPublicFNP.ownerRows (ownerRequest x))
noncomputable def check (x : W) : Prop := SpernerPublicFNP.ownerValid (ownerRequest x) ∧
  PublicCandidateTest.valid (verificationRequest x)
noncomputable def finish (z : W) : W := by
  classical
  exact if DegenerateWords.small (source z) then DegenerateWords.zeroOwners (source z)
    else BoundedCandidateSearchFP.output attempts check candidate z

private theorem dimensions_fp : UnaryFn n ∧ UnaryFn m := by
  have sourceFP : source∈FP := PublicBudgetWire.physical.2
  have valuations := mem_FP_comp (f:=source) (g:=SourceProfile.raw) sourceFP SourceProfile.raw_fp
  have fields := mem_FP_comp (f:=source) (g:=InputReader.read) sourceFP InputReader.read_mem_FP
  exact ⟨(get_unary 0).comp valuations,(get_unary 1).comp fields⟩

private theorem candidate_fp (h : UnaryFn ownerChoices) : candidate∈FP := by
  have sourceFP : source∈FP := PublicBudgetWire.physical.2
  have perturbFP : perturb∈FP := mem_FP_comp (f:=fun z => pair (source z) z)
    (g:=SparseIntervalProfile.emit) (mem_FP_pair sourceFP id_mem_FP) SparseIntervalProfile.physical
  have qFP : candidateProfile∈FP := mem_FP_comp (f:=pairFst) (g:=perturb) Cobham.fstBlock_mem_FP perturbFP
  have ownerLimit : UnaryFn (ownerChoices ∘ pairFst) := h.comp Cobham.fstBlock_mem_FP
  have i : UnaryFn (fun x : W => (pairSnd x).length) := UnaryFn.index
  have faceFP : candidateFace∈FP := mem_FP_pair qFP ((i.div ownerLimit).replicate_mem_FP true)
  have sampleFP : candidateSample∈FP := mem_FP_comp (f:=candidateFace) (g:=FaceSampleWords.sample)
    faceFP FaceSampleWords.sample_fp
  have argsFP : candidateInput∈FP := mem_FP_pair (mem_FP_pair qFP sampleFP)
    ((i.mod ownerLimit).replicate_mem_FP true)
  exact mem_FP_comp (f:=candidateInput) (g:=SampleOwnerBytes.output) argsFP SampleOwnerBytes.physical

private theorem checkSource_fp : checkSource∈FP :=
  mem_FP_comp (f:=pairFst) (g:=source) Cobham.fstBlock_mem_FP PublicBudgetWire.physical.2

private theorem initial_fp : InputReader.initial∈FP := by
  unfold InputReader.initial
  exact take_mem_FP id_mem_FP
    ((UnaryFn.length id_mem_FP).sub (UnaryFn.length SpernerPublicInputValidation.finalSuffix_mem_FP))

private theorem ownerInitial_fp : ownerInitial∈FP :=
  mem_FP_comp (f:=checkSource) (g:=InputReader.initial) checkSource_fp initial_fp

private theorem ownerRequest_fp (hc : candidate∈FP) : ownerRequest∈FP :=
  mem_FP_pair (a:=ownerInitial) (b:=candidate) ownerInitial_fp hc

private theorem quotaRequest_fp : quotaRequest∈FP := by
  unfold quotaRequest
  exact mem_FP_pair
    (mem_FP_comp (f:=checkSource) (g:=IntegralSourceFields.lower) checkSource_fp IntegralSourceFields.fields_fp.1)
    (mem_FP_comp (f:=checkSource) (g:=IntegralSourceFields.upper) checkSource_fp IntegralSourceFields.fields_fp.2)

private theorem verificationRequest_fp (hc : candidate∈FP) : verificationRequest∈FP := by
  unfold verificationRequest
  exact mem_FP_pair quotaRequest_fp
    (mem_FP_comp (f:=ownerRequest) (g:=SpernerPublicFNP.ownerRows)
      (ownerRequest_fp hc) SpernerPublicFNP.ownerRows_mem_FP)

private theorem check_fp (hc : candidate∈FP) : FPPred check := by
  unfold check
  exact (SpernerPublicFNP.ownerValid_pred.comp (ownerRequest_fp hc)).and
    (PublicCandidateTest.valid_pred.comp (verificationRequest_fp hc))

theorem physical : finish ∈ FP := by
  classical
  have sourceFP : source∈FP := PublicBudgetWire.physical.2
  have caps := IntervalCandidateBudget.physical dimensions_fp.1 dimensions_fp.2 (UnaryFn.length id_mem_FP)
  have count : UnaryFn attempts := caps.1.mul caps.2
  have candidates := candidate_fp caps.2
  have checked := check_fp candidates
  have main : BoundedCandidateSearchFP.output attempts check candidate ∈ FP :=
    BoundedCandidateSearchFP.output_fp count checked candidates
  have small := DegenerateWords.physical.2.comp sourceFP
  have trivial := mem_FP_comp (f:=source) (g:=DegenerateWords.zeroOwners) sourceFP DegenerateWords.physical.1
  exact small.ite_mem_FP trivial main

private def good (I : IntegralInput) (w : W) : Prop := ∃ A : Allocation I.n I.m,
    w=allocationBits A ∧ IntegralSolution I.lo I.hi (toReal I.values) A

private theorem valid_iff_good (I : IntegralInput) (i : ℕ) :
    check (child (PublicSearchClock.middle I.word) i) ↔
      good I (candidate (child (PublicSearchClock.middle I.word) i)) := by
  classical
  let z := PublicSearchClock.middle I.word
  have sourceEq : source z=I.word := PublicBudgetWire.preserves 20 I.word
  let v : SpernerPublicAllocationRelation.Instance := ⟨I.n,I.m,I.positive,I.values⟩
  have initial : InputReader.initial I.word=SpernerPublicAllocationRelation.source v :=
    (InputSyntax.normalized I.positive I.values I.lo I.hi).1
  have fields := IntegralSourceFields.fields_exact I.positive I.values I.lo I.hi
  have lo : IntegralSourceFields.lower I.word=rat (I.lo:ℚ) := fields.1
  have hi : IntegralSourceFields.upper I.word=rat (I.hi:ℚ) := fields.2.1
  let a := candidate (child z i)
  let owner := pair (SpernerPublicAllocationRelation.source v) a
  have ownerSpec := SpernerPublicFNP.ownerValid_on_source v a
  change check (child z i) ↔ good I a
  simp only [check,verificationRequest,ownerRequest,ownerInitial,quotaRequest,checkSource,Function.comp_apply,
    child,pairFst_pair,sourceEq,initial,lo,hi]
  change SpernerPublicFNP.ownerValid owner ∧ PublicCandidateTest.valid
    (pair (pair (rat (I.lo:ℚ)) (rat (I.hi:ℚ))) (SpernerPublicFNP.ownerRows owner)) ↔ good I a
  constructor
  · rintro ⟨valid,checked⟩
    obtain ⟨A,hA⟩ := ownerSpec.mp valid
    have row := SpernerPublicFNP.ownerRows_on_code v A
    have howner : owner=pair (SpernerPublicAllocationRelation.source v) (allocationBits A) :=
      congrArg (pair (SpernerPublicAllocationRelation.source v)) hA
    rw [howner,row] at checked
    exact ⟨A,hA,(PublicCandidateTest.valid_agrees I.positive I.lo I.hi I.admissible I.values A).1 checked⟩
  · rintro ⟨A,hA,ok⟩
    refine ⟨ownerSpec.mpr ⟨A,hA⟩,?_⟩
    have howner : owner=pair (SpernerPublicAllocationRelation.source v) (allocationBits A) :=
      congrArg (pair (SpernerPublicAllocationRelation.source v)) hA
    rw [howner,SpernerPublicFNP.ownerRows_on_code]
    exact (PublicCandidateTest.valid_agrees I.positive I.lo I.hi I.admissible I.values A).2 ok

private theorem complete (I : IntegralInput) (items : 0 < I.m) :
    ∃ i < attempts (PublicSearchClock.middle I.word), check (child (PublicSearchClock.middle I.word) i) := by
  classical
  let z := PublicSearchClock.middle I.word
  have sourceEq : source z=I.word := PublicBudgetWire.preserves 20 I.word
  let L := IntervalCandidateBudget.faces I.n I.m
  let M := IntervalCandidateBudget.owners I.n I.m
  have rooms := PublicSearchClock.funds I.positive items I.values (I.lo:ℚ) (I.hi:ℚ)
  have cap : L*M ≤ z.length := rooms.1
  have pad : (I.m+1)^I.n ≤ z.length := rooms.2
  have Mpos : 0 < M := Nat.pow_pos (by change 0 < I.n*I.m+1; omega)
  have Lpos : 0 < L := by
    apply Nat.pow_pos
    unfold IntervalCandidateBudget.base
    have cpos : 0 < IntervalCandidateBudget.c I.n := by simp [IntervalCandidateBudget.c]
    exact Nat.mul_pos (by decide) (lt_of_lt_of_le cpos (Nat.le_add_right ..))
  have Lroom : L ≤ z.length := (Nat.le_mul_of_pos_right _ Mpos).trans cap
  have Mroom : M ≤ z.length := (Nat.le_mul_of_pos_left _ Lpos).trans cap
  have nEq : n z=I.n := by
    change get 0 (SourceProfile.raw (source z))=I.n
    rw [sourceEq]
    have raw : SourceProfile.raw I.word=ComparisonRawInput.raw (SourceProfile.input I.positive I.values) :=
      SourceProfile.raw_exact I.positive I.values I.lo I.hi
    rw [raw]
    exact (ComparisonRawInput.dims (SourceProfile.input I.positive I.values) items).1
  have mEq : m z=I.m := by
    change IntegralSourceFields.items (source z)=I.m
    rw [sourceEq]
    exact SourceProfile.m_exact I.positive I.values I.lo I.hi
  have ownerEq : ownerChoices z=M := by rw [ownerChoices,nEq,mEq,min_eq_left Mroom]
  have count : attempts z=L*M := by rw [attempts,nEq,mEq,min_eq_left Lroom,ownerEq]
  let t := (ComparisonRawInput.raw (NormalizedSeed.a I)).length
  let vals := SparseIntervalProfile.values (fixedAgentProductIntegerValues I.values) t
  let Q := SourceProfile.input I.positive vals
  have rawEq : perturb z=ComparisonRawInput.raw Q := by
    rw [perturb,sourceEq]
    exact SparseIntervalProfile.word I items z pad
  have bound : ∀ i g,(fixedAgentProductIntegerValues I.values i g).natAbs≤2^t :=
    (NormalizedSeed.integer_bound I).2
  obtain ⟨⟨A,w,supported,orig⟩,few⟩ :=
    SparseIntervalProfile.generic I.positive items I.lo I.hi I.admissible
      (fixedAgentProductIntegerValues I.values) t bound
  have ok : IntegralSolution I.lo I.hi (toReal I.values) A :=
    (NormalizedSeed.solution I.lo I.hi I.values A).1 orig
  have feasible : FractionalFeasible I.lo I.hi (integralFractional A) :=
    (integralFractional_feasible_iff I.lo I.hi A).2 ok.1
  have ordered : (I.lo:ℝ) ≤ I.hi :=
    (feasible.2.2 ⟨0,I.positive⟩).1.trans (feasible.2.2 ⟨0,I.positive⟩).2
  obtain ⟨ξ,prices,dual,equal⟩ := exists_fractional_dual I.lo I.hi ordered (toReal vals)
    (integralFractional A) w feasible supported.2
  have face := fractional_optimal_face I.lo I.hi (toReal vals)
    (integralFractional A) w ξ prices feasible dual equal
  obtain ⟨y,hy,pos,retain⟩ := FaceRegions.covers vals w ξ supported.1
  let β (i : Fin I.n) := (SampleRecipients.β y i : ℝ)
  let ζ (i : Fin I.n) := (SampleRecipients.ζ y i : ℝ)
  have active (g : Fin I.m) : A g ∈ realMaximizingAgents vals β ζ g := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact (retain I.lo I.hi (integralFractional A) face).1 (A g) g (by simp [integralFractional])
  have positive (i : Fin I.n) : 0 < β i := by
    change (0:ℝ) < (SampleRecipients.β y i:ℝ)
    have p : 0 < SampleRecipients.β y i := pos i
    exact_mod_cast p
  have sparse := few β ζ positive
  obtain ⟨k,hk⟩ := FaceSampleWords.completeness vals y hy
  have codeSize : (I.n+I.n+1+(FaceRowAddress.width I.n I.m+FaceRowAddress.width I.n I.m+(I.n+I.n+1)))^(I.n+I.n+1) *
      3^(I.n+I.n+1) = L := by
    have h := congrArg (fun T : Type => Nat.card T) (IntervalCandidateBudget.code (n:=I.n) (m:=I.m))
    change Nat.card (Fin _) = Nat.card (Fin _) at h
    simpa only [Nat.card_fin] using h
  have kBound : k.val < L := by rw [←codeSize]; exact k.isLt
  have outcome : ∃ code < M,
      SampleOwnerBytes.output (child (SampleRecipients.state Q y) code)=allocationBits A :=
    SampleOwnerBytes.represents Q items y A active sparse
  obtain ⟨code,codeBound,coded⟩ := outcome
  let i := k.val*M+code
  have limit : i < attempts z := by
    rw [count]
    calc
      _ < (k.val+1)*M := by dsimp [i]; rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ kBound
  have division : i/ownerChoices z=k.val := by
    rw [ownerEq,show i=code+M*k.val by dsimp [i]; ring,
      Nat.add_mul_div_left _ _ Mpos,Nat.div_eq_of_lt codeBound,Nat.zero_add]
  have remainder : i%ownerChoices z=code := by
    rw [ownerEq,show i=code+M*k.val by dsimp [i]; ring,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt codeBound]
  have line : FaceSampleWords.sample (child (ComparisonRawInput.raw Q) k.val)=
      block (Lax109476.RationalEncoding.encodeVector y) := by
    have read := FaceSampleWords.sample_exact Q items k
    rw [show FaceSampleWords.point Q.table.values k=y from hk] at read
    exact read
  have bytes : candidate (child z i)=allocationBits A := by
    rw [candidate_child,division,remainder,rawEq,line]
    exact coded
  exact ⟨i,limit,(valid_iff_good I i).mpr ⟨A,bytes,ok⟩⟩

theorem correct (I : IntegralInput) : ∃ A : Allocation I.n I.m,
    finish (PublicSearchClock.middle I.word)=allocationBits A ∧
    IntegralSolution I.lo I.hi (toReal I.values) A := by
  classical
  let z := PublicSearchClock.middle I.word
  have sourceEq : source z=I.word := PublicBudgetWire.preserves 20 I.word
  change good I (finish z)
  by_cases small : DegenerateWords.small I.word
  · rw [finish,sourceEq,if_pos small]
    exact DegenerateWords.integral I ((DegenerateWords.on_input I).1 small)
  · have items : 0 < I.m := by
      by_contra opposite
      exact small ((DegenerateWords.on_input I).2 (Or.inl (by omega)))
    rw [finish,sourceEq,if_neg small]
    exact BoundedCandidateSearchFP.correct attempts check candidate (good I) z (complete I items)
      (fun i _ => (valid_iff_good I i).mp)
end FairDivision.FE.MixedManna.Interval.IntegralPaddedSearch
