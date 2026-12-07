import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicInputValidationProvider
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicOwnerGuards
import BalancedEF1fPO.Proofs.Manuscript.Verification.WordMachines.SpernerPublicDimensionFlagsFP
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Words.SpernerUniformBalanceTM2
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.PublicParetoTest
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.QuantifiedFairness
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Geometry.SpernerTrivialBoundaryFP
import ArithmeticPrograms.Machines.FPWordPredicates
import Complexitylib.Classes.FNP.Defs
import Complexitylib.Classes.P.DecisionFn

/-!
# Actual polynomial verification of the intrinsic FE allocation relation

The verifier checks the exact ordinary rational source spelling, exact
canonical unary owners, balance, uncapped EF[1,1], divisible swap envy-
freeness, and the actual rational Pareto LP decision. It recognizes every
allocation in the final relation, not merely allocations returned by the
existence construction or satisfying a stronger residual condition.

All dimensions vary. One-agent and empty-item sources are checked by their
unique allocation and do not run a unary agent loop for an empty table.
Malformed sources accept only the empty answer. Canonical Complexitylib
pairing is also checked explicitly before forming the paired language.
The fairness subroutine quantifies over the actual item-deletion witnesses.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerPublicFNP

open FairDivision.FE FairDivision.Optimization Complexity Complexity.Tactic.PolyTime
open SpernerPublicAllocationRelation BooleanWordCodecsTM2
open SpernerKuhnPublicFPCodecs Lax759944.BinaryWordEncoding

noncomputable def dimensionBits (z:Word):Word:=SpernerPublicDimensionFlagsFP.public (pairFst z)

def trivial (z:Word):Prop:=
  ¬ ((dimensionBits z).getD 0 false=true ∨ (dimensionBits z).getD 1 false=true)

theorem dimensionBits_mem_FP : dimensionBits∈FP:=mem_FP_comp Cobham.fstBlock_mem_FP
  SpernerPublicDimensionFlagsFP.public_mem_FP

theorem trivial_pred : FPPred trivial:=
  ((FPPred.getBit dimensionBits_mem_FP (UnaryFn.const 0)).or
    (FPPred.getBit dimensionBits_mem_FP (UnaryFn.const 1))).not

theorem trivial_on_source (a:Instance) (answer:Word) :
    trivial (pair (source a) answer) ↔ a.n=1 ∨ a.m=0 := by
  simp only [trivial,dimensionBits,pairFst_pair,SpernerPublicDimensionFlagsFP.public_on_source,
    SpernerPublicDimensionFlagsFP.bits,List.getD_cons_zero,List.getD_cons_succ,
    decide_eq_true_eq]
  have hn:=a.positive
  omega

noncomputable def balanceBits (z:Word):Word:=SpernerUniformBalanceTM2.flag (ownerRows z)
noncomputable def fairnessBits (z:Word):Word:=MixedManna.QuantifiedFairness.bits (ownerRows z)
noncomputable def paretoBits (z:Word):Word:=by
  classical
  exact [decide (¬MixedManna.Interval.PublicParetoTest.balanced (ownerRows z))]

def balancePass (z:Word):Prop:=(balanceBits z).getD 0 false=true

def fairnessPass (z:Word):Prop:=(fairnessBits z).getD 0 false=true

def paretoPass (z:Word):Prop:=¬(paretoBits z).getD 0 false=true

theorem balancePass_pred : FPPred balancePass:=FPPred.getBit
  (mem_FP_comp ownerRows_mem_FP SpernerUniformBalanceTM2.flag_mem_FP) (UnaryFn.const 0)

theorem fairnessPass_pred : FPPred fairnessPass:=FPPred.getBit
  (mem_FP_comp ownerRows_mem_FP MixedManna.QuantifiedFairness.bits_mem_FP) (UnaryFn.const 0)

theorem paretoPass_pred : FPPred paretoPass:=by
  apply (MixedManna.Interval.PublicParetoTest.balanced_pred.comp ownerRows_mem_FP).of_iff
  intro z
  classical
  simp [paretoPass,paretoBits]

private def candidate (a:Instance) (hm:0<a.m) (A:Allocation a.n a.m) :
    SpernerUniformCandidateLoadRAM.Input:=⟨a.n,a.m,a.positive,hm,a.values,A⟩

theorem balance_on_code (a:Instance) (hm:0<a.m) (A:Allocation a.n a.m) :
    balancePass (pair (source a) (allocationBits A)) ↔ IsBalanced A := by
  rw [balancePass,balanceBits,ownerRows_on_code]
  rw [show [a.n,a.m]++Lax109476Proofs.WordDecoding.encodeRows a.values++rationalParetoOwnerWords A=
      SpernerUniformCandidateLoadRAM.words (candidate a hm A) from rfl]
  rw [SpernerUniformBalanceTM2.flag_on_input]
  simpa [candidate] using SpernerUniformBalanceTM2.balanced_iff (candidate a hm A)

private theorem fairness_on_code (a:Instance) (hm:0<a.m) (A:Allocation a.n a.m) :
    fairnessPass (pair (source a) (allocationBits A)) ↔
      IsEF11 (additiveAsBundleValue (fun i g=>(a.values i g:ℝ))) A ∧
        (a.n∣a.m→IsSwapEF (fun i g=>(a.values i g:ℝ)) A) := by
  let b:MixedManna.QuantifiedFairness.Input:=⟨⟨a.n,a.m,a.positive,a.values,A⟩,hm⟩
  rw [fairnessPass,fairnessBits,ownerRows_on_code]
  rw [show [a.n,a.m]++Lax109476Proofs.WordDecoding.encodeRows a.values++rationalParetoOwnerWords A=
      SpernerDirectFairness.words b.1 from rfl]
  have flag (z : Word) : (MixedManna.QuantifiedFairness.bits z).getD 0 false=true ↔
      MixedManna.QuantifiedFairness.bits z=[true] := by
    classical
    simp only [MixedManna.QuantifiedFairness.bits,List.getD_cons_zero,List.cons.injEq,and_true]
  exact (flag _).trans (MixedManna.QuantifiedFairness.bits_correct b)

theorem pareto_on_code (a:Instance) (hm:0<a.m) (A:Allocation a.n a.m) (hA:IsBalanced A) :
    paretoPass (pair (source a) (allocationBits A)) ↔
      IsConstrainedFPO (fun i g=>(a.values i g:ℝ)) A := by
  classical
  simp only [paretoPass,paretoBits,List.getD_cons_zero,decide_eq_true_eq,not_not,ownerRows_on_code]
  exact MixedManna.Interval.PublicParetoTest.balanced_agrees a.positive a.values A

theorem trivial_properties (a:Instance) (h:a.n=1 ∨ a.m=0) (A:Allocation a.n a.m) :
    Properties a A := by
  let b:SpernerTrivialBoundaryFP.Input:=⟨a.n,a.m,a.positive,a.values,h⟩
  have hUnique:=SpernerTrivialBoundaryFP.allocation_unique b A
  rw [hUnique]
  have hg:=SpernerTrivialBoundaryFP.guarantees b
  exact ⟨hg.1,hg.2.1,hg.2.2.1,fun _=>hg.2.2.2⟩

def validVerdict (z:Word):Prop:=ownerValid z ∧
  (trivial z ∨ (balancePass z ∧ fairnessPass z ∧ paretoPass z))

theorem validVerdict_pred : FPPred validVerdict:=ownerValid_pred.and
  (trivial_pred.or (balancePass_pred.and (fairnessPass_pred.and paretoPass_pred)))

/-- Exact iff for every canonical ordinary source and every arbitrary
answer word, including owner words that the machine rejects. -/
theorem validVerdict_correct (a:Instance) (answer:Word) :
    validVerdict (pair (source a) answer) ↔ relation (source a) answer := by
  rw [relation_on_source]
  constructor
  · rintro ⟨hOwner,hChecks⟩
    obtain ⟨A,rfl⟩:=(ownerValid_on_source a answer).mp hOwner
    refine ⟨A,rfl,?_⟩
    by_cases ht:trivial (pair (source a) (allocationBits A))
    · exact trivial_properties a ((trivial_on_source a _).mp ht) A
    · rcases hChecks with hTrivial|⟨hb,hf,hp⟩
      · exact False.elim (ht hTrivial)
      · have hm:0<a.m:=by
          by_contra hm
          exact ht ((trivial_on_source a _).mpr (Or.inr (by omega)))
        have hBal:=(balance_on_code a hm A).mp hb
        have hFair:=(fairness_on_code a hm A).mp hf
        exact ⟨hBal,hFair.1,(pareto_on_code a hm A hBal).mp hp,hFair.2⟩
  · rintro ⟨A,rfl,hA⟩
    refine ⟨(ownerValid_on_source a _).mpr ⟨A,rfl⟩,?_⟩
    by_cases ht:trivial (pair (source a) (allocationBits A))
    · exact Or.inl ht
    · right
      have hm:0<a.m:=by
        by_contra hm
        exact ht ((trivial_on_source a _).mpr (Or.inr (by omega)))
      exact ⟨(balance_on_code a hm A).mpr hA.1,
        (fairness_on_code a hm A).mpr ⟨hA.2.1,hA.2.2.2⟩,
        (pareto_on_code a hm A hA.1).mpr hA.2.2.1⟩

/-- Source validity is checked independently of the owner parser. -/
def sourceVerdict (z:Word):Prop:=
  ((SpernerPublicAllocationRelation.decode (pairFst z)).isSome ∧ validVerdict z) ∨
    (¬(SpernerPublicAllocationRelation.decode (pairFst z)).isSome ∧ pairSnd z=[])

theorem sourceVerdict_pred : FPPred sourceVerdict:=
  let hs:=SpernerPublicInputValidation.valid_pred.comp Cobham.fstBlock_mem_FP
  (hs.and validVerdict_pred).or (hs.not.and
    (FPWordPredicates.wordEq Cobham.sndBlock_mem_FP (constFn_mem_FP [])))

theorem sourceVerdict_correct (input answer:Word) :
    sourceVerdict (pair input answer) ↔ relation input answer := by
  cases hd:SpernerPublicAllocationRelation.decode input with
  | none => simp [sourceVerdict,relation,hd]
  | some a =>
      have hs:=decode_some_source hd
      rw [←hs]
      simpa [sourceVerdict] using validVerdict_correct a answer

def paired (z:Word):Prop:=z=pair (pairFst z) (pairSnd z) ∧ sourceVerdict z

theorem paired_pred : FPPred paired:=(FPWordPredicates.wordEq id_mem_FP
  (mem_FP_pair Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP)).and sourceVerdict_pred

theorem paired_correct (z:Word) : paired z ↔ z∈pairLang relation := by
  constructor
  · rintro ⟨hPair,hVerdict⟩
    refine ⟨pairFst z,pairSnd z,hPair,?_⟩
    apply (sourceVerdict_correct _ _).mp
    simpa only [←hPair] using hVerdict
  · rintro ⟨input,answer,rfl,h⟩
    exact ⟨by simp,(sourceVerdict_correct input answer).mpr h⟩

noncomputable def decision (z:Word):Word:=by
  classical
  exact if paired z then [true] else [false]

theorem decision_mem_FP : decision∈FP:=by
  classical
  exact paired_pred.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [false])

theorem relation_polyBalanced : PolyBalanced relation := by
  refine ⟨Polynomial.X,?_⟩
  intro input answer h
  simpa using SpernerPublicAllocationRelation.answer_length h

/-- Actual uniform FNP membership of the exact intrinsic source relation,
independently of any EOL reduction or existence proof. -/
theorem relation_mem_FNP : relation∈FNP := by
  refine ⟨relation_polyBalanced,mem_P_of_decisionFn decision_mem_FP ?_⟩
  intro z
  rw [←paired_correct]
  by_cases h:paired z <;> simp [decision,h]

end FairDivision.FE.SpernerPublicFNP
