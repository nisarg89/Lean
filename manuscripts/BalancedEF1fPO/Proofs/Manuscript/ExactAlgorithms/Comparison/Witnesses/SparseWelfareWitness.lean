import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedOwnerRows
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.OriginalIndexedWitness
import BalancedEF1fPO.Proofs.Manuscript.Existence

/-! Sparse owner codes recover all required guarantees simultaneously on the two original item-count branches. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.SparseWelfareWitness
open FairDivision.Optimization Complexity RationalWordOpsFP UniformLaxProgramFP IndexedScoreWords
theorem many {p m : ℕ} (v : Fin (p+1)→Fin m→ℚ) (h : p+1 ≤ m) :
    let a:=OriginalIndexedWitness.table v h
    ∃ k : IndexedComparisonCoverage.Code p m, ∃ c<((p+1)*m+1)^(2*(p+1)), ∃ A : Allocation (p+1) m,
      OriginalAllocationChecks.good v A ∧
      IndexedOwnerRows.owners (child (state a (IndexedFractionalWitness.x a k)) c)=block (rationalParetoOwnerWords A) := by
  classical
  let a:=OriginalIndexedWitness.table v h
  have hm : 0 < a.m:= (Nat.zero_lt_succ p).trans_le h
  obtain ⟨k,A,good,supp,extra⟩:=OriginalIndexedWitness.contains v h
  let x:=IndexedFractionalWitness.x a k
  let q:=state a x
  have dims:=ComparisonRawInput.dims (IndexedMiddleWord.instanceOf a) hm
  have n : agents q=p+1 := by simpa [agents,raw,q,state,IndexedMiddleWord.instanceOf] using dims.1
  have m' : items q=m := by change items q=a.m;simpa [items,raw,q,state,IndexedMiddleWord.instanceOf] using dims.2
  have wins (g : Fin m) : IndexedOwnerRows.baseOwner q n (Nat.zero_lt_succ p) g∈OriginalIndexedWitness.winners a k g :=
    IndexedOwnerRows.wins a hm x n g
  have d:=SparseOwnerCodes.extra A (IndexedOwnerRows.baseOwner q n (Nat.zero_lt_succ p)) (OriginalIndexedWitness.winners a k) supp wins
  obtain ⟨c,hc,code⟩:=IndexedOwnerRows.represents q n m' (Nat.zero_lt_succ p) A (d.trans extra)
  exact ⟨k,c,hc,A,good,code⟩
theorem few {p m : ℕ} (v : Fin (p+1)→Fin m→ℚ) (h : m<p+1) (q : List Bool) (n : agents q=p+1) (g : items q=m) :
    ∃ c<((p+1)*m+1)^(2*(p+1)), ∃A : Allocation (p+1) m,
      OriginalAllocationChecks.good v A ∧ IndexedOwnerRows.owners (child q c)=block (rationalParetoOwnerWords A) := by
  classical
  obtain ⟨A,props⟩:=Main.balanced_existence (p+1) m (Nat.zero_lt_succ p) (fun i j=>(v i j:ℝ))
  have size : (Finset.univ.filter (fun j=>A j≠IndexedOwnerRows.baseOwner q n (Nat.zero_lt_succ p) j)).card≤2*(p+1) := by
    have c:=Finset.card_filter_le (s:=(Finset.univ:Finset (Fin m))) (p:=fun j=>A j≠IndexedOwnerRows.baseOwner q n (Nat.zero_lt_succ p) j)
    simp only [Finset.card_univ,Fintype.card_fin] at c;omega
  obtain ⟨c,hc,code⟩:=IndexedOwnerRows.represents q n g (Nat.zero_lt_succ p) A size
  exact ⟨c,hc,A,props,code⟩
end FairDivision.FE.MixedManna.SparseWelfareWitness
