import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Search.DefaultWinnerWords
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Witnesses.SparseAllocationWords

/-! Sampling a score face and changing at most two owners per agent gives canonical allocation rows on every query. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.IndexedOwnerRows
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP IndexedScoreWords
abbrev W := List Bool
noncomputable def fallback (u : W) := DefaultWinnerWords.chosen u % agents (pairFst u)
noncomputable def owners := SparseAllocationWords.emitOwners agents items fallback
theorem owners_fp : owners∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have hn : UnaryFn agents:=(BoundedLaxFieldsFP.get_unary 0).comp f
  have hm : UnaryFn items:=(BoundedLaxFieldsFP.get_unary 1).comp f
  exact SparseAllocationWords.emit_fp hn hm (DefaultWinnerWords.chosen_unary.mod (hn.comp f))
noncomputable def baseOwner {n m : ℕ} (q : W) (hn : agents q=n) (pos : 0 < n) (g : Fin m) : Fin n := ⟨fallback (child q g),by
  simp only [fallback,child,pairFst_pair,hn];exact Nat.mod_lt _ pos⟩
theorem any {n m : ℕ} (q : W) (hn : agents q=n) (hm : items q=m) (pos : 0 < n) (c : ℕ) :
    ∃ A : Allocation n m, owners (child q c)=block (rationalParetoOwnerWords A) ∧
      ∀g : Fin m,(A g).val=SparseOwnerCodes.owner n m (2*n) c g (baseOwner q hn pos g) := by
  exact SparseAllocationWords.emits _ _ _ q hn hm c (baseOwner q hn pos) (fun _=>rfl) pos
theorem represents {n m : ℕ} (q : W) (hn : agents q=n) (hm : items q=m) (pos : 0 < n) (A : Allocation n m)
    (few : (Finset.univ.filter (fun g=>A g≠baseOwner q hn pos g)).card≤2*n) :
    ∃ c<(n*m+1)^(2*n),owners (child q c)=block (rationalParetoOwnerWords A) := by
  classical
  obtain ⟨c,hc,out⟩:=SparseOwnerCodes.cover A (baseOwner q hn pos) few
  obtain ⟨B,printed,agrees⟩:=any q hn hm pos c
  have eq : B=A := funext fun g=>Fin.ext ((agrees g).trans (out g))
  exact ⟨c,hc,eq ▸ printed⟩
theorem wins {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0 < a.m) (x : ComparisonMarginColumn (p+1) 0→ℚ)
    (hn : agents (state a x)=p+1) (g : Fin a.m) :
    baseOwner (state a x) hn (Nat.zero_lt_succ _) g∈rationalFaceRecipients 0 a.values x g := by
  obtain ⟨b,val,mem⟩:=DefaultWinnerWords.chosen_correct a hm x g
  have eq : baseOwner (state a x) hn (Nat.zero_lt_succ _) g=b := by
    apply Fin.ext
    change DefaultWinnerWords.chosen (child (state a x) g)%agents (pairFst (child (state a x) g))=b.val
    rw [val,show pairFst (child (state a x) g)=state a x by simp [child],hn,Nat.mod_eq_of_lt b.isLt]
  simpa only [eq] using mem
end FairDivision.FE.MixedManna.IndexedOwnerRows
