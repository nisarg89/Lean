import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedOwnerRows
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedFaceSampleWords
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedFractionalWitness
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.OriginalAllocationChecks
import FairDivision.Computation.Optimization.Convexity.BoundedCandidateSearchFP

/-! Physical single-index search over face samples and sparse allocations, checking the original valuations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace FairDivision.FE.MixedManna.IndexedAllocationSearch
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformLaxProgramFP RationalWordOpsFP BoundedLaxFieldsFP
open Lax109476Proofs.WordDecoding
abbrev W := List Bool
def pack (orig scan pad : W) := pair orig (pair scan pad)
def orig (z : W) := pairFst z
def dat (z : W) := pairFst (pairSnd z)
def room (z : W) := (pairSnd (pairSnd z)).length
def ix (z : W) := (pairSnd z).length
noncomputable def cap (z : W) := let n:=get 0 (dat z); let m:=get 1 (dat z)
  min ((n*m+1)^(2*n)) (room z)
noncomputable def view (z : W) (k : ℕ) := pair (dat z) (IndexedFaceSampleWords.sample (child (dat z) k))
noncomputable def read (u : W) := let z:=pairFst u; let t:=ix u
  IndexedOwnerRows.owners (child (view z (t/cap z)) (t%cap z))
noncomputable def valid (u : W) := OriginalAllocationChecks.accept (orig (pairFst u)++read u)
noncomputable def run (z : W) := by classical exact BoundedCandidateSearchFP.output room valid read z
def source {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (v : Fin (p+1)→Fin a.m→ℚ) (pad : W) :=
  pack (block ([p+1,a.m]++encodeRows v)) (ComparisonRawInput.raw (IndexedMiddleWord.instanceOf a)) pad
private theorem data_fp : dat∈FP := mem_FP_comp Cobham.sndBlock_mem_FP Cobham.fstBlock_mem_FP
private theorem room_unary : UnaryFn room := UnaryFn.length (mem_FP_comp Cobham.sndBlock_mem_FP Cobham.sndBlock_mem_FP)
private theorem cap_unary : UnaryFn cap := by
  have n:=(get_unary 0).comp data_fp
  have m:=(get_unary 1).comp data_fp
  exact ((n.mul m).add (UnaryFn.const 1)).powMin ((UnaryFn.const 2).mul n) room_unary
private theorem view_fp : (fun u=>view (pairFst u) (ix u/cap (pairFst u)))∈FP := by
  have d : (fun u=>dat (pairFst u))∈FP := mem_FP_comp (f:=pairFst) (g:=dat) Cobham.fstBlock_mem_FP data_fp
  have k : UnaryFn (fun u=>ix u/cap (pairFst u)):=UnaryFn.index.div (cap_unary.comp Cobham.fstBlock_mem_FP)
  have a : (fun u=>child (dat (pairFst u)) (ix u/cap (pairFst u)))∈FP:=mem_FP_pair d k.mem_FP
  exact mem_FP_pair d (mem_FP_comp (g:=IndexedFaceSampleWords.sample) a IndexedFaceSampleWords.sample_fp)
private theorem read_fp : read∈FP := by
  have c : UnaryFn (fun u=>ix u%cap (pairFst u)):=UnaryFn.index.mod (cap_unary.comp Cobham.fstBlock_mem_FP)
  have pre : (fun u=>child (view (pairFst u) (ix u/cap (pairFst u))) (ix u%cap (pairFst u)))∈FP := mem_FP_pair view_fp c.mem_FP
  exact mem_FP_comp (g:=IndexedOwnerRows.owners) pre IndexedOwnerRows.owners_fp
private theorem valid_pred : FPPred valid := by
  have sourceFP : (fun u=>orig (pairFst u))∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have appended := Cobham.appendFn_mem_FP sourceFP read_fp
  exact OriginalAllocationChecks.accept_pred.comp appended
theorem run_fp : run∈FP := by
  classical
  exact BoundedCandidateSearchFP.output_fp room_unary valid_pred read_fp
theorem atIndex {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (v : Fin (p+1)→Fin a.m→ℚ)
    (pad : W) (hm : 0 < a.m) (k : IndexedComparisonCoverage.Code p a.m) :
    view (source a v pad) k=IndexedScoreWords.state a (IndexedFractionalWitness.x a k) := by
  simp only [view,source,pack,dat,pairSnd_pair,pairFst_pair,IndexedScoreWords.state]
  exact congrArg _ (IndexedFaceSampleWords.sample_exact a hm k)
theorem dimensions {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (v : Fin (p+1)→Fin a.m→ℚ)
    (pad : W) (hm : 0 < a.m) (k : ℕ) :
    IndexedScoreWords.agents (view (source a v pad) k)=p+1 ∧ IndexedScoreWords.items (view (source a v pad) k)=a.m := by
  simpa [view,source,pack,dat,IndexedScoreWords.agents,IndexedScoreWords.items,IndexedScoreWords.raw,IndexedMiddleWord.instanceOf]
    using ComparisonRawInput.dims (IndexedMiddleWord.instanceOf a) hm
theorem correct {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (v : Fin (p+1)→Fin a.m→ℚ)
    (pad : W) (hm : 0 < a.m)
    (width : ((p+1)*a.m+1)^(2*(p+1))≤pad.length)
    (witness : ∃ k c : ℕ, k*((p+1)*a.m+1)^(2*(p+1))+c<pad.length ∧ c<((p+1)*a.m+1)^(2*(p+1)) ∧
      ∃ A : Allocation (p+1) a.m, OriginalAllocationChecks.good v A ∧
      IndexedOwnerRows.owners (child (view (source a v pad) k) c)=block (rationalParetoOwnerWords A)) :
    ∃ A : Allocation (p+1) a.m, run (source a v pad)=block (rationalParetoOwnerWords A) ∧ OriginalAllocationChecks.good v A := by
  classical
  let z:=source a v pad
  let B:=((p+1)*a.m+1)^(2*(p+1))
  have dim:=ComparisonRawInput.dims (IndexedMiddleWord.instanceOf a) hm
  have sz : room z=pad.length := by simp [room,z,source,pack]
  have capB : cap z=B := by
    simp only [cap,z,source,pack,dat,pairFst_pair,pairSnd_pair]
    change min (((get 0 (ComparisonRawInput.raw (IndexedMiddleWord.instanceOf a)))*(get 1 _)+1)^
      (2*get 0 _)) (room z)=B
    rw [dim.1,dim.2,sz];exact min_eq_left width
  have Bpos : 0 < B := by dsimp [B];positivity
  have roweq (t : ℕ) : read (child z t)=IndexedOwnerRows.owners (child (view z (t/B)) (t%B)) := by
    simp only [read,ix,child,pairFst_pair,pairSnd_pair,List.length_replicate,capB]
  have checker (t : ℕ) (A : Allocation (p+1) a.m) (em : read (child z t)=block (rationalParetoOwnerWords A)) :
      valid (child z t) ↔ OriginalAllocationChecks.good v A := by
    have file : orig z++block (rationalParetoOwnerWords A)=Interval.PublicParetoTest.file v A := by
      simp [orig,z,source,pack,Interval.PublicParetoTest.file,block,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append]
    rw [valid,show pairFst (child z t)=z by simp [child],em,file]
    exact OriginalAllocationChecks.correct (Nat.zero_lt_succ p) hm v A
  apply BoundedCandidateSearchFP.correct room valid read (fun w=>∃ A : Allocation (p+1) a.m,w=block (rationalParetoOwnerWords A) ∧ OriginalAllocationChecks.good v A) z
  · obtain ⟨k,c,lt,lc,A,g,em⟩:=witness
    let t:=k*B+c
    have lhs : t=c+B*k := by dsimp [t];ring
    change c<B at lc
    have idx : t/B=k := by rw [lhs,Nat.add_mul_div_left _ _ Bpos,Nat.div_eq_of_lt lc,Nat.zero_add]
    have ex : t%B=c := by rw [lhs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lc]
    have eq : read (child z t)=block (rationalParetoOwnerWords A) := by rw [roweq,idx,ex];exact em
    exact ⟨t,sz ▸ lt,(checker t A eq).2 g⟩
  · intro t _ ok
    have dim':=dimensions a v pad hm (t/B)
    obtain ⟨A,em,_⟩:=IndexedOwnerRows.any (view z (t/B)) dim'.1 dim'.2 (Nat.zero_lt_succ p) (t%B)
    have eq := (roweq t).trans em
    exact ⟨A,eq,(checker t A eq).1 ok⟩
end FairDivision.FE.MixedManna.IndexedAllocationSearch
