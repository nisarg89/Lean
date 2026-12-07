import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.FractionalAttemptWords
import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.FractionalSearch
import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.PublicSearchClock
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.DegenerateWords
import FairDivision.Computation.Optimization.Convexity.BoundedCandidateSearchFP

/-! Enumerate fractional candidate faces on the physically padded original interval input. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace FairDivision.FE.MixedManna.Interval.FractionalPaddedSearch
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open UniformLaxProgramFP BoundedLaxFieldsFP
abbrev W := List Bool

noncomputable def raw := SourceProfile.raw ∘ PublicBudgetWire.unpack
noncomputable def n (z : W) := PublicBudgetWire.n (PublicBudgetWire.unpack z)
noncomputable def m (z : W) := PublicBudgetWire.m (PublicBudgetWire.unpack z)
noncomputable def attempts (z : W) := min (IntervalCandidateBudget.faces (n z) (m z)) z.length
noncomputable def call (x : W) :=
  let z := pairFst x
  let sample := FaceSampleWords.sample (pair (raw z) (pairSnd x))
  let src := PublicBudgetWire.unpack z
  pair (pair (raw z) sample) (pair (IntegralSourceFields.lower src) (IntegralSourceFields.upper src))
noncomputable def finish (z : W) : W := by
  classical
  exact if m z = 0 then [] else BoundedCandidateSearchFP.output attempts
    (FractionalAttemptWords.accept ∘ call) (FractionalAttemptWords.answer ∘ call) z

theorem physical : finish ∈ FP := by
  classical
  have f := Cobham.fstBlock_mem_FP
  have t := Cobham.sndBlock_mem_FP
  have source := PublicBudgetWire.physical.2
  have rawFP : raw∈FP := mem_FP_comp source SourceProfile.raw_fp
  have mn : UnaryFn m := (UnaryFn.length source).min ((get_unary 1).comp (mem_FP_comp source InputReader.read_mem_FP))
  have nFP : UnaryFn n := UnaryFn.ite (FPPred.eq mn (UnaryFn.const 0)) (UnaryFn.const 0)
    ((UnaryFn.length source).min ((get_unary 0).comp rawFP))
  have count := (IntervalCandidateBudget.physical nFP mn (UnaryFn.length id_mem_FP)).1
  have arg := mem_FP_comp (mem_FP_pair (mem_FP_comp f rawFP) t) FaceSampleWords.sample_fp
  have q : (PublicBudgetWire.unpack ∘ pairFst) ∈ FP :=
    mem_FP_comp (f:=pairFst) (g:=PublicBudgetWire.unpack) f source
  have v : (raw ∘ pairFst) ∈ FP := mem_FP_comp (f:=pairFst) (g:=raw) f rawFP
  have lows := mem_FP_comp (f:=PublicBudgetWire.unpack ∘ pairFst) (g:=IntegralSourceFields.lower)
    q IntegralSourceFields.fields_fp.1
  have highs := mem_FP_comp (f:=PublicBudgetWire.unpack ∘ pairFst) (g:=IntegralSourceFields.upper)
    q IntegralSourceFields.fields_fp.2
  have request : call∈FP := mem_FP_pair (mem_FP_pair v arg) (mem_FP_pair lows highs)
  exact (FPPred.eq mn (UnaryFn.const 0)).ite_mem_FP (constFn_mem_FP [])
    (BoundedCandidateSearchFP.output_fp count (FractionalAttemptWords.physical.1.comp request)
      (mem_FP_comp request FractionalAttemptWords.physical.2))

private def good (I : FractionalInput) (w : W) : Prop := ∃ x : Fin I.n → Fin I.m → ℚ,
  w=fractionalOutput x ∧ DivisibleSolution I.lo I.hi (toReal I.values) (toReal x)

private theorem codeSize (n m : ℕ) :
    (n+n+1+(FaceRowAddress.width n m+FaceRowAddress.width n m+(n+n+1)))^(n+n+1) *
      3^(n+n+1) = IntervalCandidateBudget.faces n m := by
  have h := congrArg (fun T : Type => Nat.card T) (IntervalCandidateBudget.code (n:=n) (m:=m))
  change Nat.card (Fin _) = Nat.card (Fin _) at h
  simpa only [Nat.card_fin] using h

private theorem m_exact (I : FractionalInput) : m (PublicSearchClock.middle I.word)=I.m := by
  unfold m
  rw [show PublicBudgetWire.unpack (PublicSearchClock.middle I.word)=I.word from
    PublicBudgetWire.preserves 20 I.word]
  exact (PublicBudgetWire.dims I.positive I.values I.lo I.hi).1

private theorem attempts_exact (I : FractionalInput) (hm : 0 < I.m) :
    attempts (PublicSearchClock.middle I.word)=IntervalCandidateBudget.faces I.n I.m := by
  let z := PublicSearchClock.middle I.word
  have unpack : PublicBudgetWire.unpack z=I.word := PublicBudgetWire.preserves 20 I.word
  have agents : n z=I.n := by
    rw [n,unpack]
    exact (PublicBudgetWire.dims I.positive I.values I.lo I.hi).2.trans (if_neg hm.ne')
  have enough := (PublicSearchClock.funds I.positive hm I.values I.lo I.hi).1
  have hfaces : IntervalCandidateBudget.faces I.n I.m ≤ z.length := by
    have one : 1 ≤ IntervalCandidateBudget.owners I.n I.m := Nat.one_le_pow _ _ (by omega)
    exact (Nat.le_mul_of_pos_right _ one).trans enough
  change attempts z=_
  rw [attempts,agents,m_exact I,min_eq_left hfaces]

private theorem call_exact (I : FractionalInput) (hm : 0 < I.m) (k : FaceSampleWords.Code I.n I.m) :
    call (child (PublicSearchClock.middle I.word) k.val)=SampleAllocationProgram.input
      (SourceProfile.input I.positive I.values) I.lo I.hi (FaceSampleWords.point I.values k) := by
  let z := PublicSearchClock.middle I.word
  let a := SourceProfile.input I.positive I.values
  have unpack : PublicBudgetWire.unpack z=I.word := PublicBudgetWire.preserves 20 I.word
  have rawEq : raw z=ComparisonRawInput.raw a := by
    change SourceProfile.raw (PublicBudgetWire.unpack z)=_
    rw [unpack]
    exact SourceProfile.raw_exact I.positive I.values I.lo I.hi
  have quota := IntegralSourceFields.fields_exact I.positive I.values I.lo I.hi
  have lower : IntegralSourceFields.lower I.word=rat I.lo := quota.1
  have upper : IntegralSourceFields.upper I.word=rat I.hi := quota.2.1
  have line : FaceSampleWords.sample (pair (ComparisonRawInput.raw a) (List.replicate k.val true)) =
      block (Lax109476.RationalEncoding.encodeVector (FaceSampleWords.point I.values k)) :=
    FaceSampleWords.sample_exact a hm k
  change call (child z k.val)=SampleAllocationProgram.input a I.lo I.hi _
  simp only [call,child,pairFst_pair,pairSnd_pair,rawEq,unpack,lower,upper,line]
  rfl

private theorem sound (I : FractionalInput) (hm : 0 < I.m) (i : ℕ)
    (hi : i < attempts (PublicSearchClock.middle I.word))
    (hit : FractionalAttemptWords.accept (call (child (PublicSearchClock.middle I.word) i))) :
    good I (FractionalAttemptWords.answer (call (child (PublicSearchClock.middle I.word) i))) := by
  have klt : i < IntervalCandidateBudget.faces I.n I.m := by simpa only [attempts_exact I hm] using hi
  let k : FaceSampleWords.Code I.n I.m := ⟨i,by rwa [codeSize]⟩
  rw [← show k.val=i from rfl,call_exact I hm k] at hit ⊢
  exact (FractionalAttemptWords.exact_test (SourceProfile.input I.positive I.values)
    hm I.lo I.hi (FaceSampleWords.point I.values k)).2 hit

private theorem complete (I : FractionalInput) (hm : 0 < I.m) :
    ∃ i < attempts (PublicSearchClock.middle I.word),
      FractionalAttemptWords.accept (call (child (PublicSearchClock.middle I.word) i)) := by
  classical
  obtain ⟨x,hx,_⟩ := FractionalSearch.correct I
  obtain ⟨v,hv,success⟩ := List.exists_of_findSome?_eq_some hx
  let w := SampleRecipients.β v
  let ξ := SampleRecipients.ζ v
  by_cases weights : ∀ i, 0 < w i
  · have solved : SampleLPReply.reply I.lo I.hi I.values w ξ=some x := by
      change (if ∀ i, 0 < w i then SampleLPReply.reply I.lo I.hi I.values w ξ else none)=some x at success
      rwa [if_pos weights] at success
    obtain ⟨k,rfl⟩ := FaceSampleWords.completeness I.values v hv
    have bound : k.val < attempts (PublicSearchClock.middle I.word) := by
      rw [attempts_exact I hm,←codeSize]
      exact k.isLt
    refine ⟨k.val,bound,?_⟩
    rw [call_exact I hm k]
    exact (FractionalAttemptWords.exact_test (SourceProfile.input I.positive I.values) hm I.lo I.hi _).1.mpr
      ⟨weights,x,solved⟩
  · have hw : ¬∀ i, 0 < v (FaceRegions.weight I.n i).succ := weights
    simp only [FractionalSearch.attempt,if_neg hw,reduceCtorEq] at success

theorem correct (I : FractionalInput) : ∃ x : Fin I.n → Fin I.m → ℚ,
    finish (PublicSearchClock.middle I.word)=fractionalOutput x ∧
    DivisibleSolution I.lo I.hi (toReal I.values) (toReal x) := by
  classical
  change good I (finish (PublicSearchClock.middle I.word))
  by_cases empty : I.m=0
  · rw [finish,m_exact I,if_pos empty]
    exact DegenerateWords.fractional I empty
  · rw [finish,m_exact I,if_neg empty]
    let z := PublicSearchClock.middle I.word
    have hm : 0 < I.m := Nat.pos_of_ne_zero empty
    refine BoundedCandidateSearchFP.correct attempts (FractionalAttemptWords.accept ∘ call)
      (FractionalAttemptWords.answer ∘ call) (good I) z ?_ ?_
    · simpa only [Function.comp_apply,z] using complete I hm
    · intro i hi hit
      simp only [Function.comp_apply] at hit ⊢
      exact sound I hm i hi hit
end FairDivision.FE.MixedManna.Interval.FractionalPaddedSearch
