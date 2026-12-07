import BalancedEF1fPO.Proofs.Shared.Verification.Rational.FiniteWitness

/-! Exact rational values corresponding to the optional-deletion envy flow of the interval problem. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.LabelValues
open FairDivision.Optimization
variable {n m : ℕ}
def option (f : Fin m → ℚ) (X : Finset (Fin m)) (s : Fin (m+1)) : ℚ :=
  if h : s.val < m then if ⟨s.val,h⟩ ∈ X then f ⟨s.val,h⟩ else 0 else 0
noncomputable def best (f : Fin m → ℚ) (X : Finset (Fin m)) := Finset.univ.sup' Finset.univ_nonempty (option f X)
def value (v : Fin n → Fin m → ℚ) (A : Allocation n m) (i j : Fin n) := ∑ g ∈ bundle A j, v i g
noncomputable def residual (v : Fin n → Fin m → ℚ) (A : Allocation n m) (i j : Fin n) :=
  value v A i j-value v A i i-best (v i) (bundle A j)-best (fun g=> -v i g) (bundle A i)
noncomputable def flow (v : Fin n → Fin m → ℚ) (A : Allocation n m) (w : Fin n → ℚ) (delta : ℚ) (i j : Fin n) :=
  max (w i*residual v A i j+(1/4)*(w j-w i)-2*delta) 0
noncomputable def div (v : Fin n → Fin m → ℚ) (A : Allocation n m) (w : Fin n → ℚ) (delta : ℚ) (i : Fin n) :=
  (∑ j,flow v A w delta i j)-(∑ j,flow v A w delta j i)
theorem best_real (f : Fin m → ℚ) (X : Finset (Fin m)) : (best f X:ℝ)=prefixBest (fun g=>(f g:ℝ)) X 1 := by
  classical
  let s0 : Fin (m+1):=Fin.last m
  have h0 : 0 ≤ best f X := by
    have h:=Finset.le_sup' (option f X) (Finset.mem_univ s0)
    change option f X s0 ≤ best f X at h
    rwa [show option f X s0=0 by simp [s0,option]] at h
  have hitem (g : Fin m) (hg : g∈X) : f g ≤ best f X := by
    have h:=Finset.le_sup' (option f X) (Finset.mem_univ (Fin.castSucc g))
    change option f X (Fin.castSucc g) ≤ best f X at h
    rwa [show option f X (Fin.castSucc g)=f g by simp [option,g.isLt,hg]] at h
  obtain ⟨s,_,hs⟩:=Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (m+1))).Nonempty) (option f X)
  apply le_antisymm
  · change ((Finset.univ.sup' _ (option f X):ℚ):ℝ) ≤ _
    rw [hs]
    unfold option
    split_ifs with h hg
    · let g : Fin m:=⟨s.val,h⟩
      have singleton : ({g}:Finset (Fin m)) ∈ prefixCandidates X 1 := by simp [prefixCandidates,g,hg]
      exact (Finset.sum_singleton (f:=fun a => (f a:ℝ)) (a:=g)).ge.trans (Finset.le_sup' (fun D => ∑ a ∈ D, (f a:ℝ)) singleton)
    all_goals simpa using prefixBest_nonneg (fun g=>(f g:ℝ)) X 1
  · refine Finset.sup'_le _ _ (fun D hD=> ?_)
    obtain ⟨hsub,hcard⟩ : D⊆X ∧ D.card≤1 := by simpa [prefixCandidates] using hD
    by_cases hz : D=∅
    · simpa [hz] using (show (0:ℝ)≤(best f X:ℝ) by exact_mod_cast h0)
    · have hp:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
      obtain ⟨g,rfl⟩:=Finset.card_eq_one.mp (by omega : D.card=1)
      have hg:=hitem g (hsub (Finset.mem_singleton_self g))
      simpa using (show (f g:ℝ) ≤ (best f X:ℝ) by exact_mod_cast hg)
theorem residual_real (v : Fin n → Fin m → ℚ) (A : Allocation n m) (i j : Fin n) :
    (residual v A i j:ℝ)=envyResidual (toReal v) A i j := by
  simp [residual,value,envyResidual,toReal,additiveValue,best_real] <;> rfl
theorem div_real (v : Fin n → Fin m → ℚ) (A : Allocation n m) (w : Fin n → ℚ) (delta : ℚ) (i : Fin n) :
    (div v A w delta i:ℝ)=orderedFlowDivergence (envyFlow (toReal v) (fun j=>(w j:ℝ)) (1/4) delta) A i := by
  have step (a b : Fin n) : (flow v A w delta a b:ℝ)=envyFlow (toReal v) (fun j=>(w j:ℝ)) (1/4) delta A a b := by
    simp [flow,envyFlow,residual_real]
  simp [div,orderedFlowDivergence,step]
end FairDivision.FE.MixedManna.Interval.LabelValues
