import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Search.IndexedSupportedCall
import FairDivision.Computation.Optimization.Convexity.BoundedCandidateSearchFP

/-! The first positive supported LP answer in the physical candidate reservoir. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.IndexedCandidateSearch
open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization UniformLaxProgramFP RationalWordOpsFP
open Lax109476Proofs.WordDecoding IndexedMiddleWord
abbrev W := List Bool
def digits (z : W) := (pairSnd z).length
def query (z : W) := pair (pairFst (pairFst z)) (pairSnd z)
noncomputable def view (z : W) := pair (pairFst (pairFst z)) (IndexedFaceSampleWords.sample (query z))
noncomputable def read (z : W) := IndexedSupportedCall.answer (view z)
noncomputable def ok (z : W) := IndexedScoreWords.positive (view z) ∧ BoundedLaxFieldsFP.get 0 (read z)=1
noncomputable def run (z : W) := by classical exact BoundedCandidateSearchFP.output digits ok read z
private theorem physical : read∈FP ∧ FPPred ok := by
  classical
  have hf := Cobham.fstBlock_mem_FP
  have hd := mem_FP_comp hf hf
  have hq : query∈FP := Cobham.pairFn_mem_FP hd Cobham.sndBlock_mem_FP
  have hv : view∈FP := Cobham.pairFn_mem_FP hd (mem_FP_comp hq IndexedFaceSampleWords.sample_fp)
  have hr : read∈FP := mem_FP_comp hv IndexedSupportedCall.answer_fp
  exact ⟨hr,(IndexedScoreWords.checks.1.comp hv).and (FPPred.eq ((BoundedLaxFieldsFP.get_unary 0).comp hr) (UnaryFn.const 1))⟩
theorem run_fp : run∈FP := by
  classical
  exact BoundedCandidateSearchFP.output_fp UnaryFn.index physical.2 physical.1
private theorem found (q : DivisibleSupportedLaxProgram.Input) :
    BoundedLaxFieldsFP.get 0 (block (DivisibleSupportedLaxActualCallTM2.answerWords q))=1 ↔
      (DivisibleSupportedLaxActualCallTM2.solution q).isSome := by
  have head (u : List ℕ) : BoundedLaxFieldsFP.get 0 (block (1::u))=1 := by
    apply BoundedLaxFieldsFP.get_agrees 0 (1::u)
    rw [BooleanWordCodecsTM2.encodeSymbols_length]
    simp [Lax759944.BinaryWordEncoding.encode,Lax759944.BinaryWordEncoding.encodeNat]
    omega
  cases h : DivisibleSupportedLaxActualCallTM2.solution q with
  | none =>
      simp only [DivisibleSupportedLaxActualCallTM2.answerWords,h]
      have hz : BoundedLaxFieldsFP.get 0 (block [0])=0 := BoundedLaxFieldsFP.get_agrees 0 [0] (by decide)
      simp [hz]
  | some y => simp [DivisibleSupportedLaxActualCallTM2.answerWords,h,head]
theorem run_exact {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0<a.m) (pad : W)
    (enough : Fintype.card (IndexedComparisonCoverage.Code p a.m) ≤ pad.length) :
    ∃ y : Fin (p+1)→Fin a.m→ℚ, run (pair (ComparisonRawInput.raw (instanceOf a)) pad)=block (1::encodeRows y) ∧
      IsEqualMassFractional (fun i g=>(y i g:ℝ)) ∧ IsDivisibleEF (fun i g=>(a.values i g:ℝ)) (fun i g=>(y i g:ℝ)) ∧
      IsDivisiblePO (fun i g=>(a.values i g:ℝ)) (fun i g=>(y i g:ℝ)) := by
  classical
  let z := pair (ComparisonRawInput.raw (instanceOf a)) pad
  have bound : digits z=pad.length := by simp [digits,z]
  have val (k : IndexedComparisonCoverage.Code p a.m) : view (child z k)=IndexedScoreWords.state a (IndexedFractionalWitness.x a k) := by
    unfold view query IndexedScoreWords.state
    simp only [z,child,pairFst_pair,pairSnd_pair]
    exact congrArg _ (IndexedFaceSampleWords.sample_exact a hm k)
  have ans (k : IndexedComparisonCoverage.Code p a.m) : read (child z k)=block (DivisibleSupportedLaxActualCallTM2.answerWords (IndexedFractionalWitness.query a hm k)) := by
    rw [read,val]; exact IndexedSupportedCall.answer_exact a hm _
  have hit (k : IndexedComparisonCoverage.Code p a.m) : ok (child z k) ↔
      (∀i,0<(IndexedFractionalWitness.query a hm k).beta i) ∧ (DivisibleSupportedLaxActualCallTM2.solution (IndexedFractionalWitness.query a hm k)).isSome := by
    rw [ok,val,ans,IndexedScoreWords.positive_exact _ hm _,found]
    rfl
  obtain ⟨k,pos,hf⟩ := IndexedFractionalWitness.complete a hm
  have hk := (hit k).2 ⟨pos,hf⟩
  let i := BoundedCandidateSearchFP.index digits ok z
  have ik : i≤k.val := by
    by_contra! hlt
    have hn := List.not_of_lt_findIdx (xs:=List.range (digits z)) (p:=fun j=>decide (ok (child z j))) hlt
    have hn' : ¬ok (child z k) := by simpa using hn
    exact hn' hk
  let j : IndexedComparisonCoverage.Code p a.m := ⟨i,lt_of_le_of_lt ik k.isLt⟩
  have ji : i < digits z := by
    rw [bound]
    exact (lt_of_le_of_lt ik k.isLt).trans_le (by simpa using enough)
  have accepted : ok (child z j) := by
    have H : (List.range (digits z)).findIdx (fun t=>decide (ok (child z t))) < (List.range (digits z)).length := by simpa [i,BoundedCandidateSearchFP.index] using ji
    simpa [j,i,BoundedCandidateSearchFP.index] using (List.findIdx_getElem (w:=H))
  obtain ⟨jpos,jok⟩ := (hit j).1 accepted
  obtain ⟨y,hout,hy⟩ := IndexedFractionalWitness.sound _ jpos jok
  refine ⟨y,?_,hy⟩
  change read (child z j)=_
  rw [ans,hout]
  rfl
end FairDivision.FE.MixedManna.IndexedCandidateSearch
