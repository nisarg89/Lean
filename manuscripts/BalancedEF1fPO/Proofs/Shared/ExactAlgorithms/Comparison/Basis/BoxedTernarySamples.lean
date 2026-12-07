import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedBasisSampling
import Mathlib.Algebra.BigOperators.Fin

/-! A sign-independent list of boxed comparison candidates indexed by two bounded integers. -/

set_option autoImplicit false

namespace FairDivision.FE.BoxedTernarySamples
open BoxedBasisSampling

variable {r c : ℕ}
def sign (digit : Fin 3) : Ordering := if digit=0 then .lt else if digit=1 then .eq else .gt
def digit : Ordering → Fin 3 | .lt => 0 | .eq => 1 | .gt => 2

def basis (r c : ℕ) (code : Fin ((c+(r+c))^c)) : Basis r c :=
  (Finset.univ.image (finFunctionFinEquiv.symm code : Fin c → Fin (c+(r+c))))ᶜ

def signs (S : Basis r c) (h : S.card=r+c) (code : Fin (3^c)) (z : LocalRows S) : Ordering :=
  sign (finFunctionFinEquiv.symm code ((boxedBasisReducedOrderEquiv S h).symm z).val)

def pairPoint (row : Fin r → Ordering → Fin c → ℚ) (b : Fin r → ℚ) (lo hi : Fin c → ℚ)
    (pair : Fin ((c+(r+c))^c) × Fin (3^c)) : Fin c → ℚ :=
  let S := basis r c pair.1
  if h : S.card=r+c then
    sample (fun i => row i (extend .eq S (signs S h pair.2) i)) b lo hi S h
  else lo

def point (row : Fin r → Ordering → Fin c → ℚ) (b : Fin r → ℚ) (lo hi : Fin c → ℚ)
    (k : Fin (((c+(r+c))^c)*(3^c))) : Fin c → ℚ :=
  pairPoint row b lo hi (finProdFinEquiv.symm k)

def points (row : Fin r → Ordering → Fin c → ℚ) (b : Fin r → ℚ) (lo hi : Fin c → ℚ) :=
  List.ofFn (point row b lo hi)

theorem count (row : Fin r → Ordering → Fin c → ℚ) (b : Fin r → ℚ) (lo hi : Fin c → ℚ) :
    (points row b lo hi).length = (3*(c+(r+c)))^c := by
  simp [points,mul_pow,Nat.mul_comm]

theorem basis_surjective (S : Basis r c) (h : S.card=r+c) :
    ∃ code, basis r c code = S := by
  classical
  have hc : Sᶜ.card = c := by rw [Finset.card_compl,h,Fintype.card_fin]; omega
  let e := Sᶜ.orderIsoOfFin hc
  let f (j : Fin c) := (e j).val
  refine ⟨finFunctionFinEquiv f,?_⟩
  have hr : Finset.univ.image f = Sᶜ := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact (e j).property
    · intro hi
      let y : ↥(Sᶜ : Basis r c) := ⟨i,hi⟩
      exact Finset.mem_image.mpr ⟨e.symm y,Finset.mem_univ _,congrArg Subtype.val (e.apply_symm_apply y)⟩
  simp only [basis,Equiv.symm_apply_apply,hr,compl_compl]

theorem signs_surjective (S : Basis r c) (h : S.card=r+c) (u : LocalRows S → Ordering) :
    ∃ code, signs S h code = u := by
  let e := boxedBasisReducedOrderEquiv S h
  let f (i : Fin c) : Fin 3 := if hi : i ∈ boxedBasisVariableColumns S then digit (u (e ⟨i,hi⟩)) else 0
  refine ⟨finFunctionFinEquiv f,?_⟩
  funext z
  have hsd (o : Ordering) : sign (digit o) = o := by cases o <;> decide
  simp [signs,f,(e.symm z).property,e,hsd]

theorem covers (row : Fin r → Ordering → Fin c → ℚ) (label : Fin r → Ordering)
    (b : Fin r → ℚ) (lo hi : Fin c → ℚ) (margin : Fin c) (x : Fin c → ℚ)
    (found : boxedReducedPositiveMarginSearch (fun i => row i (label i)) b lo hi margin = some x) :
    x ∈ points row b lo hi := by
  obtain ⟨S,h,labels,H⟩ := BoxedBasisSampling.covers .eq row label b lo hi margin x found
  obtain ⟨kb,hb⟩ := basis_surjective S h
  subst S
  obtain ⟨ks,hs⟩ := signs_surjective _ h labels
  subst labels
  apply List.mem_ofFn.mpr
  refine ⟨finProdFinEquiv (kb,ks),?_⟩
  rw [point,Equiv.symm_apply_apply]
  simpa only [pairPoint,dif_pos h] using H

end FairDivision.FE.BoxedTernarySamples
