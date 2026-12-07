import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.FaceRegions

/-! The shifted comparison grid right-hand side uses at most two valuations. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.GridRowSums
open FaceRegions HomogeneousFaces

def total {n m : ℕ} (v : Fin n → Fin m → ℚ) (i : Fin (n+n + m*(n*n))) : ℚ :=
  match finSumFinEquiv.symm i with
  | .inl _ => 1
  | .inr k => let z := finProdFinEquiv.symm k
              let ij := finProdFinEquiv.symm z.2
              v ij.1 z.1 - v ij.2 z.1

def signedTotal (second : Bool) (s : Ordering) (q : ℚ) : ℚ :=
  if second then (if s=.eq then -q else 0)
  else (if s=.eq then 0 else -1) + (if s=.lt then -q else q)

theorem sum_row {n m : ℕ} (v : Fin n → Fin m → ℚ) (i : Fin (n+n + m*(n*n))) :
    ∑ j, rows v i j = total v i := by
  have unitSum (j : Fin (n+n)) (q : ℚ) : (∑ t, unit j q t)=q := by simp [unit]
  have scoreSum (i : Fin n) (g : Fin m) : (∑ t, scoreRow v i g t) = v i g-1 := by
    simp only [scoreRow,Finset.sum_sub_distrib,unitSum]
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp only [rows,total,finSumFinEquiv_symm_apply_castAdd,unitSum]
  · simp only [rows,total,finSumFinEquiv_symm_apply_natAdd,Finset.sum_sub_distrib,scoreSum]
    ring

theorem margin_sum {r c : ℕ} (A : Fin r → Fin c → ℚ) (i : Fin (r+r)) (s : Ordering) :
    ∑ j, marginRow A i s j =
      Sum.elim (fun k => signedTotal false s (∑ j, A k j))
        (fun k => signedTotal true s (∑ j, A k j)) (finSumFinEquiv.symm i) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [marginRow,finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl]
    rw [Fin.sum_univ_succ]
    cases s <;> simp [signedTotal,Finset.sum_neg_distrib]
  · simp only [marginRow,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr]
    rw [Fin.sum_univ_succ]
    cases s <;> simp [signedTotal,Finset.sum_neg_distrib]

theorem shifted_rhs {n m : ℕ} (v : Fin n → Fin m → ℚ) (s : Ordering)
    (key : BoxedOmittedEquations.Column ((n+n+m*(n*n))+(n+n+m*(n*n))) ((n+n)+1)) :
    (BoxedOmittedLP.line (marginRow (rows v)) (fun _ => 0) (fun _ => -1) (fun _ => 1) key s).2 =
      match boxedWeakColumnFinEquiv _ _ key with
      | .inl _ => 0
      | .inr (.inl i) => Sum.elim (fun k => signedTotal false s (total v k))
          (fun k => signedTotal true s (total v k)) (finSumFinEquiv.symm i)
      | .inr (.inr _) => 2 := by
  unfold BoxedOmittedLP.line
  cases boxedWeakColumnFinEquiv _ _ key with
  | inl j => rfl
  | inr i =>
    cases i with
    | inl i => simp only [mul_neg, mul_one,Finset.sum_neg_distrib,zero_sub,neg_neg,margin_sum,sum_row]
    | inr j => norm_num

end FairDivision.FE.MixedManna.Interval.GridRowSums
