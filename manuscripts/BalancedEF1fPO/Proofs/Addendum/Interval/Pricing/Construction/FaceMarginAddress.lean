import BalancedEF1fPO.Proofs.Addendum.Interval.Pricing.Construction.GridRowSums

/-! Two ternary-sign rows per comparison, with an explicit margin coordinate. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.FaceMarginAddress
open HomogeneousFaces GridRowSums

def original (r i : ℕ) := if i < r then i else i-r
def mid {α : Type} (r i d j : ℕ) (a zero minusOne : α) (neg : α→α) :=
  if i < r then if j=0 then (if d=1 then zero else minusOne) else (if d=0 then neg a else a)
  else if j=0 then zero else if d=1 then neg a else zero
def shift {α : Type} (r i d : ℕ) (a zero minusOne : α) (neg : α→α) (add : α→α→α) :=
  if i < r then add (if d=1 then zero else minusOne) (if d=0 then neg a else a)
  else if d=1 then neg a else zero
theorem mid_exact {r c : ℕ} (A : Fin r→Fin c→ℚ) (a : ℕ→ℕ→ℚ) (ha : ∀ (i:Fin r) (j:Fin c),a i j=A i j)
    (i : Fin (r+r)) (d : Fin 3) (j : Fin (c+1)) :
    mid r i d j (a (original r i) (j.val-1)) 0 (-1) Neg.neg=marginRow A i (BoxedTernarySamples.sign d) j := by
  refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
  · refine Fin.cases ?_ (fun t=> ?_) j <;> fin_cases d <;>
      simp [mid,original,marginRow,BoxedTernarySamples.sign,k.isLt,ha]
  · have off : ¬r+k.val < r:=by omega
    simp only [marginRow,finSumFinEquiv_symm_apply_natAdd]
    refine Fin.cases ?_ (fun t=> ?_) j <;> fin_cases d <;>
      simp [mid,original,BoxedTernarySamples.sign,off,ha]
theorem shift_exact {r c : ℕ} (A : Fin r→Fin c→ℚ) (s : ℕ→ℚ) (hs : ∀ i:Fin r,s i=∑j,A i j)
    (i : Fin (r+r)) (d : Fin 3) :
    shift r i d (s (original r i)) 0 (-1) Neg.neg (·+·)=0-∑ j,marginRow A i (BoxedTernarySamples.sign d) j*(-1) := by
  simp only [mul_neg,mul_one,Finset.sum_neg_distrib,zero_sub,neg_neg,margin_sum]
  refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
  · fin_cases d <;> simp [shift,original,BoxedTernarySamples.sign,signedTotal,k.isLt,hs]
  · have off : ¬r+k.val < r:=by omega
    simp only [finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr]
    fin_cases d <;> simp [shift,original,BoxedTernarySamples.sign,signedTotal,off,hs]
end FairDivision.FE.MixedManna.Interval.FaceMarginAddress
