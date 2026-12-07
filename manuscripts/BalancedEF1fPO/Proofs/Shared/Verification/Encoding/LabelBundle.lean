import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.LabelSource
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.LabelValues
import ArithmeticPrograms.Rational.RationalWordSumFP
import ArithmeticPrograms.Rational.RationalWordExtremumFP

/-! Actual encoded utility sums and signed optional-deletion extrema. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace FairDivision.FE.MixedManna.Interval.LabelBundle
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
abbrev W := List Bool
def idx (z : W) := (pairSnd z).length
def base (u : W) := pairFst (pairFst u)
def query (z : W) (i j : ℕ) := child (child z i) j
def count (u : W) := LabelSource.M (base u)
def own (u : W) := child (pairFst u) (idx (pairFst u))
noncomputable def term (negate : Bool) (t : W) :=
  let u:=pairFst t
  let z:=base u
  let g:=idx t
  let v:=LabelSource.val z (idx (pairFst u)) g
  if g < LabelSource.M z ∧ LabelSource.owner z g=idx u then if negate then run .sub (rat 0) v else v else rat 0
noncomputable def utility := RationalWordSumFP.sum count (term false)
noncomputable def deletion (negate : Bool) := RationalWordExtremumFP.extreme true (fun u=>count u+1) (term negate)
noncomputable def residual (u : W) := run .sub (run .sub (run .sub (utility u) (utility (own u))) (deletion false u)) (deletion true (own u))
private theorem term_fp (b : Bool) : term b∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have ff:=mem_FP_comp f f
  have fff:=mem_FP_comp ff f
  have items : UnaryFn count:=LabelSource.fields.2.1.comp ff
  have reads:=LabelSource.reads fff (UnaryFn.index.comp ff) UnaryFn.index
  have guard:=(FPPred.lt UnaryFn.index (LabelSource.fields.2.1.comp fff)).and (FPPred.eq reads.1 (UnaryFn.index.comp f))
  cases b
  · exact guard.ite_mem_FP reads.2.2 (constFn_mem_FP _)
  · exact guard.ite_mem_FP (run_mem_FP .sub (constFn_mem_FP _) reads.2.2) (constFn_mem_FP _)
theorem bits : utility∈FP ∧ (∀ b,deletion b∈FP) ∧ residual∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have items : UnaryFn count:=LabelSource.fields.2.1.comp (mem_FP_comp f f)
  have u : utility∈FP := RationalWordSumFP.sum_fp items (term_fp false)
  have del (b : Bool) : deletion b∈FP := RationalWordExtremumFP.extreme_fp true (items.add (UnaryFn.const 1)) (term_fp b)
  have self : own∈FP:=mem_FP_pair f (UnaryFn.index.comp f).mem_FP
  exact ⟨u,del,run_mem_FP .sub (run_mem_FP .sub (run_mem_FP .sub u (mem_FP_comp (g:=utility) self u)) (del false)) (mem_FP_comp (g:=deletion true) self (del true))⟩
theorem exact_value {n m : ℕ} (z : W) (v : Fin n → Fin m → ℚ) (A : Allocation n m) (w : Fin n → ℚ) (d : ℚ)
    (sp : LabelSource.Spells z v A w d) (i j : Fin n) :
    residual (query z i j)=rat (LabelValues.residual v A i j) := by
  classical
  let scale (b : Bool) (g : Fin m) := if b then -v i g else v i g
  let a (j : Fin n) (b : Bool) (g : ℕ) : ℚ := if h:g < m then if A ⟨g,h⟩=j then scale b ⟨g,h⟩ else 0 else 0
  have atCount (t : Fin n) : count (query z i t) = m := by simp only [count,base,query,child,pairFst_pair,sp.hm]
  have word (t : Fin n) (b : Bool) (g : ℕ) : term b (child (query z i t) g)=rat (a t b g) := by
    have size := sp.hm
    simp only [term,base,idx,query,child,pairFst_pair,pairSnd_pair,List.length_replicate,size]
    by_cases hg:g < m
    · let item : Fin m:=⟨g,hg⟩
      rw [show LabelSource.owner z g=(A item).val from sp.ha item]
      rw [show LabelSource.val z i g=rat (v i item) from sp.hv i item]
      by_cases ha:A item=t
      · simp [a,scale,hg,item,show A ⟨g,hg⟩=t from ha,ha,run_rat,Op.eval]
        split <;> simp
      · have hn : (A item).val≠t.val:=fun eq=>ha (Fin.ext eq)
        simp [a,hg,item,hn,show A ⟨g,hg⟩≠t from ha]
    · simp [a,hg]
  have util (t : Fin n) : utility (query z i t)=rat (LabelValues.value v A i t) := by
    rw [utility,RationalWordSumFP.sum_exact _ (a t false) (fun g _ => word t false g),atCount,←Fin.sum_univ_eq_sum_range]
    congr 1
    simp [a,scale,LabelValues.value,bundle,Finset.sum_filter]
  have del (t : Fin n) (b : Bool) : deletion b (query z i t)=rat (LabelValues.best (scale b) (bundle A t)) := by
    have entries (s : Fin (m+1)) : term b (child (query z i t) s.val)=rat (LabelValues.option (scale b) (bundle A t) s) := by
      rw [word]
      simp only [a,LabelValues.option,bundle,Finset.mem_filter,Finset.mem_univ,true_and]
    obtain ⟨j,_,eq,le⟩:=RationalWordExtremumFP.correct true (k:=fun u=>count u+1) (entry:=term b) (query z i t)
      (by rw [atCount]) (Nat.succ_pos m) (LabelValues.option (scale b) (bundle A t)) entries
    refine eq.trans (congrArg rat (le_antisymm (Finset.le_sup' _ (Finset.mem_univ j)) (Finset.sup'_le _ _ (fun s _=>le s))))
  have ownq : own (query z i j)=query z i i := by simp [own,idx,query,child]
  rw [residual,ownq,util,util,del,del,run_rat,run_rat,run_rat]
  rfl
end FairDivision.FE.MixedManna.Interval.LabelBundle
