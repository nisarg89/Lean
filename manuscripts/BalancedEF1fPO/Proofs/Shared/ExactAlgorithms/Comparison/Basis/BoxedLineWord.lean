import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.GridEquationWord

/-! Native dispatch for the lower, sign and upper equations of any boxed sampling LP. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.BoxedLineWord
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformLaxProgramFP RationalWordOpsFP
abbrev W := List Bool
def idx (z : W) := (pairSnd z).length
def coeff (c r : W→ℕ) (mid : W→W) (z : W) :=
  let s:=pairFst z; let k:=pairFst s; let q:=pairFst k
  if idx k<c q then (if idx z=idx k then rat 1 else rat 0)
  else if idx k<c q+r q then mid (child (child (child q (idx k-c q)) (idx s)) (idx z))
  else (if idx z=idx k-(c q+r q) then rat 1 else rat 0)
def rhs (c r : W→ℕ) (mid width : W→W) (z : W) :=
  let k:=pairFst z; let q:=pairFst k
  if idx k<c q then rat 0 else if idx k<c q+r q then mid (child (child q (idx k-c q)) (idx z))
  else width (child q (idx k-(c q+r q)))
theorem coeff_fp {c r : W→ℕ} {mid : W→W} (hc : UnaryFn c) (hr : UnaryFn r) (hm : mid∈FP) : coeff c r mid∈FP := by
  have up := Cobham.fstBlock_mem_FP
  have two := mem_FP_comp up up
  have three := mem_FP_comp two up
  have ix : UnaryFn idx := UnaryFn.index
  have childfp {a : W→W} {i : W→ℕ} (ha : a∈FP) (hi : UnaryFn i) : (fun z=>child (a z) (i z))∈FP :=
    Cobham.pairFn_mem_FP ha hi.mem_FP
  have cap := hc.comp three
  have bank := cap.add (hr.comp three)
  have key := ix.comp two
  have unit {a : W→ℕ} (h : UnaryFn a) := (FPPred.eq ix h).ite_mem_FP (constFn_mem_FP (rat 1)) (constFn_mem_FP (rat 0))
  exact (FPPred.lt key cap).ite_mem_FP (unit key) ((FPPred.lt key bank).ite_mem_FP
    (mem_FP_comp (childfp (childfp (childfp three (key.sub cap)) (ix.comp up)) ix) hm) (unit (key.sub bank)))
theorem rhs_fp {c r : W→ℕ} {mid width : W→W} (hc : UnaryFn c) (hr : UnaryFn r)
    (hm : mid∈FP) (hw : width∈FP) : rhs c r mid width∈FP := by
  have up := Cobham.fstBlock_mem_FP
  have two := mem_FP_comp up up
  have three := mem_FP_comp two up
  have ix : UnaryFn idx := UnaryFn.index
  have childfp {a : W→W} {i : W→ℕ} (ha : a∈FP) (hi : UnaryFn i) : (fun z=>child (a z) (i z))∈FP :=
    Cobham.pairFn_mem_FP ha hi.mem_FP
  have cap := hc.comp two
  have bank := cap.add (hr.comp two)
  have key := ix.comp up
  exact (FPPred.lt key cap).ite_mem_FP (constFn_mem_FP (rat 0)) ((FPPred.lt key bank).ite_mem_FP
    (mem_FP_comp (childfp (childfp two (key.sub cap)) ix) hm) (mem_FP_comp (childfp two (key.sub bank)) hw))
theorem exact_entries {C R : ℕ} (c r : W → ℕ) (q : W) (hc : c q=C) (hr : r q=R)
    (A : Fin R → Ordering → Fin C → ℚ) (b : Fin R → ℚ) (lo hi : Fin C → ℚ) (mid shift width : W→W)
    (hm : ∀ (i : Fin R) (s : Fin 3) (j : Fin C),mid (child (child (child q i) s) j)=rat (A i (BoxedTernarySamples.sign s) j))
    (hs : ∀ (i : Fin R) (s : Fin 3),shift (child (child q i) s)=rat (b i-∑j,A i (BoxedTernarySamples.sign s) j*lo j))
    (hw : ∀(j : Fin C),width (child q j)=rat (hi j-lo j)) :
    (∀(k : Fin (C+(R+C))) (s : Fin 3) (j : Fin C),coeff c r mid (child (child (child q k) s) j)=
      rat ((BoxedOmittedLP.line A b lo hi k (BoxedTernarySamples.sign s)).1 j)) ∧
    (∀(k : Fin (C+(R+C))) (s : Fin 3),rhs c r shift width (child (child q k) s)=
      rat ((BoxedOmittedLP.line A b lo hi k (BoxedTernarySamples.sign s)).2)) := by
  have ix (z : W) (i : ℕ) : idx (child z i)=i := by simp [idx,child]
  have fst (z : W) (i : ℕ) : pairFst (child z i)=z := by simp [child]
  have line₁ (k : Fin C) : boxedWeakColumnFinEquiv R C (k.castAdd (R+C))=.inl k := by
    change (Equiv.sumCongr _ _) (finSumFinEquiv.symm _) = _
    rw [finSumFinEquiv_symm_apply_castAdd]; rfl
  have line₂ (k : Fin R) : boxedWeakColumnFinEquiv R C ((k.castAdd C).natAdd C)=.inr (.inl k) := by
    change (Equiv.sumCongr _ _) (finSumFinEquiv.symm _) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    apply congrArg Sum.inr; exact finSumFinEquiv_symm_apply_castAdd k
  have line₃ (k : Fin C) : boxedWeakColumnFinEquiv R C ((k.natAdd R).natAdd C)=.inr (.inr k) := by
    change (Equiv.sumCongr _ _) (finSumFinEquiv.symm _) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    apply congrArg Sum.inr; exact finSumFinEquiv_symm_apply_natAdd k
  constructor
  all_goals intro k s
  · intro j
    refine Fin.addCases (fun i=>?_) (fun a=>?_) k
    · by_cases h : j=i <;> simp_all [coeff,BoxedOmittedLP.line,Fin.ext_iff]
    · refine Fin.addCases (fun i=>?_) (fun i=>?_) a
      · have no : ¬ C+i.val<C := by omega
        simp [coeff,BoxedOmittedLP.line,line₂,ix,fst,hc,hr,no,i.isLt,hm]
      · have no : ¬ C+(R+i.val)<C := by omega
        have he : C+(R+i.val)-(C+R)=i.val := by omega
        have no' : ¬ C+(R+i.val)<C+R := by omega
        by_cases h : j=i <;> simp_all [coeff,BoxedOmittedLP.line,Fin.ext_iff]
  · refine Fin.addCases (fun i=>?_) (fun a=>?_) k
    · simp [rhs,BoxedOmittedLP.line,line₁,ix,fst,hc,i.isLt]
    · refine Fin.addCases (fun i=>?_) (fun i=>?_) a
      · have no : ¬ C+i.val<C := by omega
        simp [rhs,BoxedOmittedLP.line,line₂,ix,fst,hc,hr,no,i.isLt,hs]
      · have no : ¬ C+(R+i.val)<C := by omega
        have he : C+(R+i.val)-(C+R)=i.val := by omega
        have no' : ¬ C+(R+i.val)<C+R := by omega
        simp [rhs,BoxedOmittedLP.line,line₃,ix,fst,hc,hr,no,no',he,hw]
end FairDivision.FE.MixedManna.BoxedLineWord
