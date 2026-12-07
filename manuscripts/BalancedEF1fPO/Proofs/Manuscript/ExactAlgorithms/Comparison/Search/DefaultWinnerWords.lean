import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedScoreWords
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentRationalCandidates

/-! Least maximizing recipients of sampled price points, read from the physical rational score table. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.DefaultWinnerWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open IndexedScoreWords
abbrev W := List Bool
noncomputable def probe (z : W) := let u:=pairFst z; let q:=pairFst u
  best (child q (idx u+items q*idx z))
noncomputable def chosen (u : W) := by
  classical
  exact (List.range (agents (pairFst u))).findIdx fun i=>decide (probe (child u i))
theorem chosen_unary : UnaryFn chosen := by
  classical
  have f:=Cobham.fstBlock_mem_FP
  have ff:=mem_FP_comp f f
  have m : UnaryFn items:=(BoundedLaxFieldsFP.get_unary 1).comp f
  have n : UnaryFn agents:=(BoundedLaxFieldsFP.get_unary 0).comp f
  have key:=(UnaryFn.index.comp f).add ((m.comp ff).mul UnaryFn.index)
  have row : FPPred probe := checks.2.comp (mem_FP_pair ff key.mem_FP)
  exact (n.comp f).find row
theorem chosen_correct {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0<a.m)
    (x : ComparisonMarginColumn (p+1) 0→ℚ) (g : Fin a.m) :
    ∃ b : Fin (p+1), chosen (child (state a x) g)=b.val ∧ b∈rationalFaceRecipients 0 a.values x g := by
  classical
  let q:=state a x
  let u:=child q g
  have hd:=ComparisonRawInput.dims (IndexedMiddleWord.instanceOf a) hm
  have n : agents q=p+1 := by simpa [q,state,agents,raw,IndexedMiddleWord.instanceOf] using hd.1
  have m : items q=a.m := by simpa [q,state,items,raw,IndexedMiddleWord.instanceOf] using hd.2
  have pr (b : Fin (p+1)) : probe (child u b) ↔ b∈rationalFaceRecipients 0 a.values x g := by
    simp only [probe,u,child,pairFst_pair,idx,pairSnd_pair,List.length_replicate,m]
    have h:=best_exact a hm x b g
    rw [show (finProdFinEquiv (b,g)).val=g.val+a.m*b.val from rfl] at h
    apply h.trans
    constructor
    · intro H; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩
    · intro H; exact (Finset.mem_filter.mp H).2
  obtain ⟨b,hb⟩ := Finset.exists_max_image (Finset.univ:Finset (Fin (p+1)))
    (fun i=>x (.inl (.inl i))*a.values i g-comparisonPotential 0 (comparisonMarginPoint x) i)
    (⟨0,Finset.mem_univ _⟩)
  have mb : b∈rationalFaceRecipients 0 a.values x g := by
    simp only [rationalFaceRecipients,rationalMaximizingAgents,Finset.mem_filter,Finset.mem_univ,true_and]
    intro j
    exact hb.2 j (Finset.mem_univ j)
  let test := fun i : ℕ=>decide (probe (child u i))
  let j := (List.range (p+1)).findIdx test
  have inside : j<p+1 := by
    have present : ∃i∈List.range (p+1),test i=true :=
      ⟨b,List.mem_range.mpr b.isLt,decide_eq_true ((pr b).2 mb)⟩
    simpa [j] using List.findIdx_lt_length_of_exists present
  have ok : test j=true := by
    have ht : j<(List.range (p+1)).length := by simpa using inside
    simpa [j] using (List.findIdx_getElem (w:=ht))
  refine ⟨⟨j,inside⟩,?_,(pr ⟨j,inside⟩).1 (of_decide_eq_true ok)⟩
  simp only [chosen,child,pairFst_pair,show agents (state a x)=p+1 from n]
  rfl
end FairDivision.FE.MixedManna.DefaultWinnerWords
