import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedLPFaceGrid

/-! Fixed-index face sampling permits repeated rows and an explicit coordinate order. -/
set_option autoImplicit false
namespace FairDivision.FE.BoxedIndexedSampling
variable {R C : ℕ} {I J : Type*} [Fintype J]
abbrev Code (r c : ℕ) := Fin (((c+(r+c))^c)*(3^c))
noncomputable def sample (f : Fin R → I) (e : Fin C ≃ J)
    (rows : I → Ordering → J → ℚ) (b : I → ℚ) (lo hi : J → ℚ) (code : Code R C) (j : J) :=
  BoxedLPFaceGrid.point (fun i s t => rows (f i) s (e t)) (b ∘ f) (lo ∘ e) (hi ∘ e) code (e.symm j)
theorem covers (f : Fin R → I) (hf : Function.Surjective f) (e : Fin C ≃ J)
    (rows : I → Ordering → J → ℚ) (b : I → ℚ) (lo hi : J → ℚ) (label : I → Ordering)
    (x : J → ℚ) (margin : J) (hrow : ∀i,b i≤∑j,rows i (label i) j * x j) (hb : ∀j,lo j≤x j ∧ x j≤hi j) :
    ∃ code : Code R C, let y := sample f e rows b lo hi code
      (∀i,b i≤∑j,rows i (label i) j * y j) ∧ (∀j,lo j≤y j ∧ y j≤hi j) ∧ x margin≤y margin := by
  let A (i : Fin R) (s : Ordering) (j : Fin C) := rows (f i) s (e j)
  let t (i : Fin R) := label (f i)
  have h : BoxedWeakFeasible (fun i => A i (t i)) (b ∘ f) (lo ∘ e) (hi ∘ e) (x ∘ e) := by
    refine ⟨?_,fun j => hb (e j)⟩
    intro i
    simpa only [A,t,Function.comp_apply,e.sum_comp (fun j => rows (f i) (label (f i)) j*x j)] using hrow (f i)
  obtain ⟨keys,labels,y,out,fy,hmargin⟩ := BoxedOmittedLP.hits A t (b ∘ f) (lo ∘ e) (hi ∘ e) (e.symm margin) (x ∘ e) h
  let s := (finFunctionFinEquiv keys,finFunctionFinEquiv (BoxedTernarySamples.digit ∘ labels))
  have sd (o : Ordering) : BoxedTernarySamples.sign (BoxedTernarySamples.digit o)=o := by cases o <;> decide
  have hr : BoxedLPFaceGrid.requests A (b ∘ f) (lo ∘ e) (hi ∘ e) s =
      fun k => BoxedOmittedLP.line A (b ∘ f) (lo ∘ e) (hi ∘ e) (keys k) (labels k) := by
    funext k
    simp [BoxedLPFaceGrid.requests,s,sd]
  have out' : BoxedLPFaceGrid.point A (b ∘ f) (lo ∘ e) (hi ∘ e) (finProdFinEquiv s)=y := by
    simp only [BoxedLPFaceGrid.point,Equiv.symm_apply_apply,hr,out,Option.getD_some]
  have eq (j : J) : sample f e rows b lo hi (finProdFinEquiv s) j=y (e.symm j) :=
    congrFun out' (e.symm j)
  refine ⟨finProdFinEquiv s,?_,?_,?_⟩
  · intro i
    obtain ⟨k,rfl⟩ := hf i
    simp only [eq]
    rw [←e.sum_comp (fun j => rows (f k) (label (f k)) j * y (e.symm j))]
    simpa only [Equiv.symm_apply_apply,A,t,Function.comp_apply] using fy.1 k
  · intro j
    rw [eq]
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using fy.2 (e.symm j)
  · rw [eq]
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hmargin
end FairDivision.FE.BoxedIndexedSampling
