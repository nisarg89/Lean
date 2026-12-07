import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Search.IndexedAllocationSearch
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndivisibleProfilePreparation
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Witnesses.SparseWelfareWitness

/-! The sparse single-index search on a positive-size original grouped valuation table. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FairDivision.FE.MixedManna.OriginalAllocationSearch
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open IndexedAllocationSearch
abbrev W := List Bool
noncomputable def args (z : W) := pack (IndivisibleProfilePreparation.orig z) (IndivisibleProfilePreparation.scan z) (pairSnd z)
noncomputable def search := IndexedAllocationSearch.run ∘ args
private theorem args_fp : args∈FP := by
  have fp:=IndivisibleProfilePreparation.physical
  unfold args pack
  exact Cobham.pairFn_mem_FP (a:=IndivisibleProfilePreparation.orig) fp.1 (Cobham.pairFn_mem_FP (a:=IndivisibleProfilePreparation.scan) (b:=pairSnd) fp.2 Cobham.sndBlock_mem_FP)
theorem search_fp : search∈FP :=
  mem_FP_comp (f:=args) (g:=IndexedAllocationSearch.run) args_fp IndexedAllocationSearch.run_fp
theorem correct {p m : ℕ} (v : Fin (p+1)→Fin m→ℚ) (hm : 0 < m) (pad : W)
    (pert : (m+1)^(p+1)≤pad.length)
    (room : Fintype.card (IndexedComparisonCoverage.Code p m)*((p+1)*m+1)^(2*(p+1))≤pad.length) :
    ∃ A : Allocation (p+1) m, search (IndivisibleProfilePreparation.input v pad)=block (rationalParetoOwnerWords A) ∧ OriginalAllocationChecks.good v A := by
  classical
  let z:=IndivisibleProfilePreparation.input v pad
  let B:=((p+1)*m+1)^(2*(p+1))
  let N:=Fintype.card (IndexedComparisonCoverage.Code p m)
  have Npos : 0<N := by
    simp only [N,IndexedComparisonCoverage.Code,BoxedIndexedSampling.Code,Fintype.card_fin,ComparisonGridIndex.cols]
    positivity
  have width : B≤pad.length := (Nat.le_mul_of_pos_left B Npos).trans room
  have key (k : ℕ) (kin : k<N) (c : ℕ) (hc : c<B) : k*B+c<pad.length := by
    apply lt_of_lt_of_le _ room
    calc
      k*B+c<k*B+B := Nat.add_lt_add_left hc _
      _=(k+1)*B := by ring
      _≤N*B := Nat.mul_le_mul_right B kin
  have orig:=IndivisibleProfilePreparation.original v pad
  by_cases many : p+1 ≤ m
  · let a:=OriginalIndexedWitness.table v many
    let u:=OriginalIndexedWitness.original v many
    have scan : IndivisibleProfilePreparation.scan z=ComparisonRawInput.raw (IndexedMiddleWord.instanceOf a) :=
      IndivisibleProfilePreparation.many u pad pert
    have phrase : search z=run (source a v pad) := by
      unfold search Function.comp args
      apply congrArg IndexedAllocationSearch.run
      change pack (IndivisibleProfilePreparation.orig z) (IndivisibleProfilePreparation.scan z) (pairSnd z)=pack (block ([p+1,m]++Lax109476Proofs.WordDecoding.encodeRows v)) (ComparisonRawInput.raw (IndexedMiddleWord.instanceOf a)) pad
      have orig' : IndivisibleProfilePreparation.orig z=block ([p+1,m]++Lax109476Proofs.WordDecoding.encodeRows v) := orig
      rw [orig',scan,show pairSnd z=pad by simp [z,IndivisibleProfilePreparation.input]]
    change ∃A,search z=_ ∧ _
    rw [phrase]
    apply IndexedAllocationSearch.correct a v pad hm width
    obtain ⟨k,c,hc,A,good,em⟩:=SparseWelfareWitness.many v many
    refine ⟨k,c,key k (by simpa [N] using k.isLt) c hc,hc,A,good,?_⟩
    rw [atIndex a v pad hm k]
    exact em
  · let a : DivisibleFixedAgentSeedTM2.Input (p+1):=⟨m,v⟩
    have small : m < p+1 := by omega
    have scan : IndivisibleProfilePreparation.scan z=ComparisonRawInput.raw (IndexedMiddleWord.instanceOf a) :=
      IndivisibleProfilePreparation.few (Nat.zero_lt_succ _) hm small v pad
    have phrase : search z=run (source a v pad) := by
      unfold search Function.comp args
      apply congrArg IndexedAllocationSearch.run
      change pack (IndivisibleProfilePreparation.orig z) (IndivisibleProfilePreparation.scan z) (pairSnd z)=pack (block ([p+1,m]++Lax109476Proofs.WordDecoding.encodeRows v)) (ComparisonRawInput.raw (IndexedMiddleWord.instanceOf a)) pad
      have orig' : IndivisibleProfilePreparation.orig z=block ([p+1,m]++Lax109476Proofs.WordDecoding.encodeRows v) := orig
      rw [orig',scan,show pairSnd z=pad by simp [z,IndivisibleProfilePreparation.input]]
    change ∃A,search z=_ ∧ _
    rw [phrase]
    apply IndexedAllocationSearch.correct a v pad hm width
    let q:=view (source a v pad) 0
    have ds:=dimensions a v pad hm 0
    obtain ⟨c,hc,A,good,em⟩:=SparseWelfareWitness.few v small q ds.1 ds.2
    exact ⟨0,c,key 0 Npos c hc,hc,A,good,em⟩
end FairDivision.FE.MixedManna.OriginalAllocationSearch
