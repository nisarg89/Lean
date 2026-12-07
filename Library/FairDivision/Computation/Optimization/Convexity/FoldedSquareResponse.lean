import FairDivision.Computation.Optimization.Convexity.FoldedSquare
import Mathlib.Algebra.BigOperators.Fin

/-! Literal dyadic coefficients for an individual folded-square cost column. -/
set_option autoImplicit false
namespace FairDivision.Optimization.FoldedSquare

theorem response {k : ℕ} (t u : Trace k) :
    upper k t-upper k u = ∑ j : Fin k,(t j.castSucc-u j.castSucc)*(1/4:ℚ)^j.val := by
  induction k with
  | zero => simp [upper]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have H := ih (fun i => t i.succ) (fun i => u i.succ)
    simp only [upper,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ] at *
    simp only [←mul_assoc,←Finset.sum_mul] 
    have hidx (i : Fin k) : i.succ.castSucc=i.castSucc.succ := rfl
    simp only [hidx,Fin.castSucc_zero] at *
    linarith

def coordinateWeight {k : ℕ} (j : Fin (k+1)) : ℚ :=
  (if j.val<k then (1/4:ℚ)^j.val else 0) - if j=0 then 1 else 0

theorem scaled_basis {k : ℕ} (M : ℚ) (j : Fin (k+1)) :
    scaled M (fun i => if i=j then 1 else 0)-scaled (k:=k) M (fun _ => 0) = 4*M^2*coordinateWeight j := by
  let d (i : Fin (k+1)) : ℚ := if i=j then 1 else 0
  have h := response d (fun _ => 0)
  have H : upper k d-upper k (fun _ => 0) = if j.val<k then (1/4:ℚ)^j.val else 0 := by
    rw [h]
    by_cases hj : j.val<k
    · let t : Fin k := ⟨j.val,hj⟩
      have he (i : Fin k) : i.castSucc=j ↔ i=t := by simp [Fin.ext_iff,t]
      simp [d,he,hj,t,ite_mul]
    · have he (i : Fin k) : i.castSucc≠j := by
        intro H
        have := congrArg Fin.val H
        dsimp at this
        omega
      simp [d,he,hj]
  change scaled M d-scaled (k:=k) M (fun _ => 0)=_
  unfold scaled coordinateWeight
  have hd : d 0 = if j=0 then 1 else 0 := by simp [d,eq_comm]
  rw [hd]
  linear_combination (4*M^2)*H

end FairDivision.Optimization.FoldedSquare
