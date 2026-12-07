import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.FractionalDual
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.HomogeneousFaces
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedLPFaceGrid

/-! An explicit sign arrangement for all weight and signed quota coordinates. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.FaceRegions
open HomogeneousFaces

def weight (n : ℕ) (i : Fin n) : Fin (n+n) := finSumFinEquiv (Sum.inl i)
def potential (n : ℕ) (i : Fin n) : Fin (n+n) := finSumFinEquiv (Sum.inr i)

def unit {k : ℕ} (j : Fin k) (a : ℚ) (t : Fin k) : ℚ := if t=j then a else 0

def scoreRow {n m : ℕ} (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) (t : Fin (n+n)) : ℚ :=
  unit (weight n i) (v i g) t - unit (potential n i) 1 t

def rows {n m : ℕ} (v : Fin n → Fin m → ℚ) (r : Fin ((n+n)+m*(n*n))) (t : Fin (n+n)) : ℚ :=
  match finSumFinEquiv.symm r with
  | .inl j => unit j 1 t
  | .inr p =>
    let z := finProdFinEquiv.symm p
    let ij := finProdFinEquiv.symm z.2
    scoreRow v ij.1 z.1 t - scoreRow v ij.2 z.1 t

noncomputable def points {n m : ℕ} (v : Fin n → Fin m → ℚ) : List (Fin ((n+n)+1) → ℚ) :=
  BoxedLPFaceGrid.points (marginRow (rows v)) (fun _ => 0) (fun _ => -1) (fun _ => 1)

theorem rows_eval {n m : ℕ} (v : Fin n → Fin m → ℚ) (x : Fin (n+n) → ℝ) :
    (∀ j : Fin (n+n), (∑ t, ((rows v (finSumFinEquiv (Sum.inl j)) t):ℝ)*x t) = x j) ∧
    ∀ (g : Fin m) (i j : Fin n),
      (∑ t, ((rows v (finSumFinEquiv (Sum.inr (finProdFinEquiv (g,finProdFinEquiv (i,j))))) t):ℝ)*x t) =
        (x (weight n i)*(v i g:ℝ)-x (potential n i))-(x (weight n j)*(v j g:ℝ)-x (potential n j)) := by
  have eu (j : Fin (n+n)) (a : ℚ) : ∑ t, (unit j a t:ℝ)*x t = (a:ℝ)*x j := by
    classical
    have e (t : Fin (n+n)) : (unit j a t:ℝ) = if t=j then (a:ℝ) else 0 := by
      by_cases h : t=j <;> simp [unit,h]
    simp [e,ite_mul,Finset.sum_ite_eq']
  have es (i g) : (∑ t, (scoreRow v i g t:ℝ)*x t) = x (weight n i)*(v i g:ℝ)-x (potential n i) := by
    simp only [scoreRow,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib,eu,Rat.cast_one,one_mul]
    ring
  refine ⟨fun j => ?_,fun g i j => ?_⟩
  · simp [rows,eu]
  · simp only [rows,Equiv.symm_apply_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib,es]

theorem count {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    (points v).length = (3*((n+n+1)+(((n+n+m*(n*n))+(n+n+m*(n*n)))+(n+n+1))))^(n+n+1) := by
  simpa only [points,BoxedLPFaceGrid.count,Fintype.card_fin]

/-- One actual sampled price vector retains the support of every fractional optimum at these prices. -/
theorem covers {n m : ℕ} (v : Fin n → Fin m → ℚ) (w ξ : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ y ∈ points v, let β := fun i => y (weight n i).succ
                    let ζ := fun i => y (potential n i).succ
                    (∀ i, 0 < β i) ∧ ∀ (lo hi : ℝ) (x : Fin n → Fin m → ℝ),
                      FaceSupport lo hi (toReal v) x w ξ → FaceSupport lo hi (toReal v) x
                        (fun i => (β i:ℝ)) (fun i => (ζ i:ℝ)) := by
  let f := Sum.elim w ξ ∘ finSumFinEquiv.symm
  obtain ⟨y,hy,hsgn⟩ := list_covers (rows v) f
  let u (j : Fin (n+n)) : ℝ := (y j.succ:ℝ)
  have castSign (q : ℚ) : compare (q:ℝ) 0 = compare q 0 := by
    rcases lt_trichotomy q 0 with h|h|h
    · rw [compare_lt_iff_lt.mpr h,compare_lt_iff_lt.mpr (by exact_mod_cast h : (q:ℝ)<0)]
    · subst q; simp
    · rw [compare_gt_iff_gt.mpr h,compare_gt_iff_gt.mpr (by exact_mod_cast h : (0:ℝ)<q)]
  have hrow (r) : compare (∑ j, (rows v r j:ℝ)*u j) 0 = compare (∑ j,(rows v r j:ℝ)*f j) 0 := by
    have e : (∑ j, (rows v r j:ℝ)*u j) = (evalRow (rows v) (fun j => y j.succ) r : ℚ) := by
      simp [u,evalRow]
    rw [e,castSign]
    exact hsgn r
  have coord (t) : compare (u t) 0 = compare (f t) 0 := by
    simpa only [(rows_eval v u).1,(rows_eval v f).1] using hrow (finSumFinEquiv (Sum.inl t))
  have fw (i) : f (weight n i)=w i := by simp [f,weight]
  have fq (i) : f (potential n i)=ξ i := by simp only [f,potential,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
  have diff (g : Fin m) (i j : Fin n) :=
    hrow (finSumFinEquiv (Sum.inr (finProdFinEquiv (g,finProdFinEquiv (i,j)))))
  simp only [(rows_eval v u).2,(rows_eval v f).2,fw,fq] at diff
  refine ⟨y,hy,?_,?_⟩
  · intro i
    have h : 0 < u (weight n i) := compare_gt_iff_gt.mp ((coord _).trans (compare_gt_iff_gt.mpr (by rw [fw]; exact hw i)))
    change 0 < (y (weight n i).succ:ℝ) at h
    exact_mod_cast h
  · intro lo hi x hs
    refine ⟨?_,?_,?_⟩
    · intro i g hp j
      have good : 0 ≤ (w i*(v i g:ℝ)-ξ i)-(w j*(v j g:ℝ)-ξ j) := sub_nonneg.mpr (hs.1 i g hp j)
      apply sub_nonneg.mp
      apply compare_ge_iff_ge.mp
      change compare ((u (weight n i)*(v i g:ℝ)-u (potential n i))-(u (weight n j)*(v j g:ℝ)-u (potential n j))) 0 ≠ .lt
      rw [diff g i j]
      exact compare_ge_iff_ge.mpr good
    · intro i hh
      apply hs.2.1
      have hq := (coord (potential n i)).symm.trans (compare_gt_iff_gt.mpr hh)
      simpa only [fq] using (compare_gt_iff_gt.mp hq)
    · intro i hh
      apply hs.2.2
      have hq := (coord (potential n i)).symm.trans (compare_lt_iff_lt.mpr hh)
      simpa only [fq] using (compare_lt_iff_lt.mp hq)

end FairDivision.FE.MixedManna.Interval.FaceRegions
