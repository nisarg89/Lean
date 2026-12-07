import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.LabelBundle

/-! The physical least-divergence colour of the addendum's regularized vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace FairDivision.FE.MixedManna.Interval.LabelColour
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open LabelBundle
abbrev W := List Bool
noncomputable def raw (u : W) :=
  let z:=base u
  let wi:=LabelSource.wt z (idx (pairFst u))
  let wj:=LabelSource.wt z (idx u)
  run .sub (run .add (run .mul wi (residual u)) (run .mul (rat (1/4)) (run .sub wj wi))) (run .mul (rat 2) (LabelSource.delta z))
noncomputable def arc (u : W) := by classical exact if RationalWordOrderFP.nonneg (raw u) then raw u else rat 0
def reverse (u : W) := query (base u) (idx u) (idx (pairFst u))
def count (z : W) := LabelSource.N (pairFst z)
noncomputable def divergence (t : W) := run .sub (RationalWordSumFP.sum count arc t) (RationalWordSumFP.sum count (arc ∘ reverse) t)
noncomputable def colour := RationalWordExtremumFP.index false LabelSource.N divergence
theorem colour_unary : UnaryFn colour := by
  classical
  have f:=Cobham.fstBlock_mem_FP
  have ff : base∈FP:=mem_FP_comp f f
  have wi:= (LabelSource.reads ff (UnaryFn.index.comp f) (UnaryFn.const 0)).2.1
  have wj:= (LabelSource.reads ff UnaryFn.index (UnaryFn.const 0)).2.1
  have hd:=mem_FP_comp (g:=LabelSource.delta) ff LabelSource.fields.2.2
  have raw_fp : raw∈FP := run_mem_FP .sub (run_mem_FP .add (run_mem_FP .mul wi LabelBundle.bits.2.2)
    (run_mem_FP .mul (constFn_mem_FP _) (run_mem_FP .sub wj wi))) (run_mem_FP .mul (constFn_mem_FP _) hd)
  have ar : arc∈FP:=(RationalWordOrderFP.nonneg_pred.comp raw_fp).ite_mem_FP raw_fp (constFn_mem_FP _)
  have rev : reverse∈FP:=mem_FP_pair (mem_FP_pair ff UnaryFn.index.mem_FP) (UnaryFn.index.comp f).mem_FP
  have n : UnaryFn count:=LabelSource.fields.1.comp f
  have div : divergence∈FP := run_mem_FP .sub (RationalWordSumFP.sum_fp n ar) (RationalWordSumFP.sum_fp n (mem_FP_comp rev ar))
  exact RationalWordExtremumFP.index_unary false LabelSource.fields.1 div
theorem colour_correct {n m : ℕ} (hn : 0<n) (z : W) (v : Fin n → Fin m → ℚ) (A : Allocation n m) (w : Fin n → ℚ) (d : ℚ)
    (sp : LabelSource.Spells z v A w d) : ∃ i : Fin n, colour z=i.val ∧
      ∀ j : Fin n, orderedFlowDivergence (envyFlow (toReal v) (fun k=>(w k:ℝ)) (1/4) d) A i ≤
        orderedFlowDivergence (envyFlow (toReal v) (fun k=>(w k:ℝ)) (1/4) d) A j := by
  classical
  have eval (i j : Fin n) : arc (query z i j)=rat (LabelValues.flow v A w d i j) := by
    have e : raw (query z i j)=rat (w i*LabelValues.residual v A i j+1/4*(w j-w i)-2*d) := by
      have hres:=LabelBundle.exact_value z v A w d sp i j
      unfold raw
      rw [hres]
      simp only [base,idx,query,child,pairFst_pair,pairSnd_pair,List.length_replicate,sp.hw,sp.hd,run_rat,Op.eval]
    simp only [arc,e,RationalWordOrderFP.nonneg_exact,LabelValues.flow]
    split_ifs with h
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h)]
  have ev (i : Fin n) : divergence (child z i)=rat (LabelValues.div v A w d i) := by
    have cnt : count (child z i)=n := by simp only [count,child,pairFst_pair,sp.hn]
    let a (j : ℕ):=if h : j < n then LabelValues.flow v A w d i ⟨j,h⟩ else 0
    let b (j : ℕ):=if h : j < n then LabelValues.flow v A w d ⟨j,h⟩ i else 0
    have ha (j : ℕ) (hj:j<count (child z i)) : arc (child (child z i) j)=rat (a j) := by
      rw [cnt] at hj
      simpa only [a,dif_pos hj,query] using eval i ⟨j,hj⟩
    have hb (j : ℕ) (hj:j<count (child z i)) : (arc ∘ reverse) (child (child z i) j)=rat (b j) := by
      rw [cnt] at hj
      change arc (reverse (child (child z i) j))=rat _
      rw [show reverse (child (child z i) j)=query z j i by simp [reverse,query,base,idx,child]]
      simpa only [b,dif_pos hj] using eval ⟨j,hj⟩ i
    rw [divergence,RationalWordSumFP.sum_exact _ a ha,RationalWordSumFP.sum_exact _ b hb,cnt,
      ←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range,run_rat]
    simp [LabelValues.div,Op.eval,a,b]
  obtain ⟨i,hi,_,opt⟩:=RationalWordExtremumFP.correct false (k:=LabelSource.N) (entry:=divergence) z sp.hn hn
    (LabelValues.div v A w d) ev
  refine ⟨i,hi,fun j=> ?_⟩
  rw [←LabelValues.div_real,←LabelValues.div_real]
  exact_mod_cast (opt j : LabelValues.div v A w d i≤LabelValues.div v A w d j)
end FairDivision.FE.MixedManna.Interval.LabelColour
