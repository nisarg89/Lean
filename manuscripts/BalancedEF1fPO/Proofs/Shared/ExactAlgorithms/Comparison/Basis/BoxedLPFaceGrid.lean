import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedOmittedLP
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.BoxedFiniteReducedMarginSearch

/-! A universal sign-independent grid whose entries are ordinary feasibility-LP replies. -/

set_option autoImplicit false

namespace FairDivision.FE.BoxedLPFaceGrid
open BoxedOmittedEquations
variable {r c : ℕ}

def requests (row : Fin r → Ordering → Fin c → ℚ) (b : Fin r → ℚ) (lo hi : Fin c → ℚ)
    (code : Fin ((c+(r+c))^c) × Fin (3^c)) : Fin c → (Fin c → ℚ) × ℚ :=
  fun k => BoxedOmittedLP.line row b lo hi (finFunctionFinEquiv.symm code.1 k)
    (BoxedTernarySamples.sign (finFunctionFinEquiv.symm code.2 k))

noncomputable def point (row : Fin r → Ordering → Fin c → ℚ) (b : Fin r → ℚ) (lo hi : Fin c → ℚ)
    (code : Fin (((c+(r+c))^c)*(3^c))) : Fin c → ℚ :=
  (BoxedOmittedLP.reply (requests row b lo hi (finProdFinEquiv.symm code)) lo).getD lo

variable {I J : Type*} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]

noncomputable def points (row : I → Ordering → J → ℚ) (b : I → ℚ) (lo hi : J → ℚ) : List (J → ℚ) :=
  List.ofFn fun k => point (fun i s j => row (weakRowEquiv I i) s (weakColumnEquiv J j))
    (weakRowRhs b) (lo ∘ weakColumnEquiv J) (hi ∘ weakColumnEquiv J) k ∘ (weakColumnEquiv J).symm

theorem count (row : I → Ordering → J → ℚ) (b : I → ℚ) (lo hi : J → ℚ) :
    (points row b lo hi).length = (3*(Fintype.card J+(Fintype.card I+Fintype.card J)))^(Fintype.card J) := by
  simp [points,mul_pow,Nat.mul_comm]

theorem covers (row : I → Ordering → J → ℚ) (label : I → Ordering) (b : I → ℚ)
    (lo hi : J → ℚ) (margin : J) (x : J → ℚ) (fx : ∀ i,b i≤∑ j,row i (label i) j*x j)
    (bx : ∀ j, lo j≤x j ∧ x j≤hi j) :
    ∃ y ∈ points row b lo hi, (∀i,b i≤∑ j,row i (label i) j*y j) ∧
      (∀ j, lo j≤y j ∧ y j≤hi j) ∧ x margin≤y margin := by
  let e := weakColumnEquiv J
  let f := weakRowEquiv I
  let rows (i : Fin (Fintype.card I)) (s : Ordering) (j : Fin (Fintype.card J)) := row (f i) s (e j)
  let s (i : Fin (Fintype.card I)) := label (f i)
  have h : BoxedWeakFeasible (fun i => rows i (s i)) (weakRowRhs b)
      (lo ∘ e) (hi ∘ e) (x ∘ e) := by
    refine ⟨?_,fun j => bx (e j)⟩
    intro i
    change b (f i) ≤ ∑ j,row (f i) (label (f i)) (e j)*x (e j)
    simpa only [e.sum_comp (fun j => row (f i) (label (f i)) j*x j)] using fx (f i)
  obtain ⟨keys,labels,y,returned,fy,hmargin⟩ := BoxedOmittedLP.hits rows s (weakRowRhs b)
    (lo ∘ e) (hi ∘ e) (e.symm margin) (x ∘ e) h
  let codes := (finFunctionFinEquiv keys,finFunctionFinEquiv (BoxedTernarySamples.digit ∘ labels))
  have hsd (t : Ordering) : BoxedTernarySamples.sign (BoxedTernarySamples.digit t) = t := by cases t <;> decide
  have req : requests rows (weakRowRhs b) (lo ∘ e) (hi ∘ e) codes =
      fun k => BoxedOmittedLP.line rows (weakRowRhs b) (lo ∘ e) (hi ∘ e) (keys k) (labels k) := by
    funext i
    simp [requests,codes,hsd,Function.comp_def]
  have delivered : point rows (weakRowRhs b) (lo ∘ e) (hi ∘ e) (finProdFinEquiv codes)=y := by
    rw [point,Equiv.symm_apply_apply,req,returned]
    rfl
  refine ⟨y ∘ e.symm,?_,?_,?_,?_⟩
  · apply List.mem_ofFn.mpr
    exact ⟨finProdFinEquiv codes,congrArg (fun u => u ∘ e.symm) delivered⟩
  · intro i
    have hy := fy.1 (f.symm i)
    change b (f (f.symm i)) ≤ ∑ j, row (f (f.symm i)) (label (f (f.symm i))) (e j) * y j at hy
    change b i ≤ ∑ j, row i (label i) j * y (e.symm j)
    rw [←e.sum_comp (fun j => row i (label i) j * y (e.symm j))]
    simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] using hy
  · intro j
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using fy.2 (e.symm j)
  · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hmargin

end FairDivision.FE.BoxedLPFaceGrid
