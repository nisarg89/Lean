import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Dual

/-! Signed-quota complementarity for every real fractional optimum, including nonintegral row bounds. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open Optimization

def FaceSupport {n m : ℕ} (lo hi : ℝ) (v x : Fin n → Fin m → ℝ) (w ξ : Fin n → ℝ) : Prop :=
  (∀ i g, 0 < x i g → ∀ j, w j*v j g-ξ j ≤ w i*v i g-ξ i) ∧
  (∀ i, 0 < ξ i → (∑ g, x i g) = hi) ∧ (∀ i, ξ i < 0 → (∑ g, x i g) = lo)

theorem fractional_dual_gap {n m : ℕ} (lo hi : ℝ) (v x : Fin n → Fin m → ℝ)
    (w ξ : Fin n → ℝ) (p : Fin m → ℝ) (hx : ∀ g, ∑ i,x i g = 1) :
    dualObjective lo hi ξ p - weightedWelfare v w x =
      ∑ i, ((∑ g, x i g*edgeSlack v w ξ p i g)+rowPenalty lo hi (∑ g,x i g) (ξ i)) := by
  have hrow (s t : ℝ) : rowPenalty lo hi s t = rowAllowance lo hi t - s*t := by
    rcases le_total 0 t with h | h
    · simp only [rowPenalty,rowAllowance,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      ring
    · simp only [rowPenalty,rowAllowance,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
  have hed (i : Fin n) : (∑ g,x i g*edgeSlack v w ξ p i g)+rowPenalty lo hi (∑ g,x i g) (ξ i) =
      (∑ g,x i g*p g)+rowAllowance lo hi (ξ i)-w i*fractionalValue v x i := by
    rw [hrow]
    have ht (g : Fin m) : x i g*edgeSlack v w ξ p i g = (x i g*p g+x i g*ξ i)-w i*(x i g*v i g) := by
      unfold edgeSlack; ring
    simp only [ht,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,fractionalValue]
    ring
  have hprice : (∑ i, ∑ g, x i g*p g) = ∑ g,p g := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hx,one_mul]
  simp only [hed,Finset.sum_sub_distrib,Finset.sum_add_distrib,hprice,dualObjective,weightedWelfare]

theorem dual_bounds_welfare {n m : ℕ} (lo hi : ℝ) (v x : Fin n → Fin m → ℝ) (w ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (hx : FractionalFeasible lo hi x) (hd : DualFeasible v w ξ p) :
    weightedWelfare v w x ≤ dualObjective lo hi ξ p := by
  apply sub_nonneg.mp
  rw [fractional_dual_gap lo hi v x w ξ p hx.2.1]
  exact Finset.sum_nonneg fun i _ => add_nonneg
    (Finset.sum_nonneg fun g _ => mul_nonneg (hx.1 i g) (edgeSlack_nonneg _ _ _ _ hd i g))
    (rowPenalty_nonnegative (hx.2.2 i).1 (hx.2.2 i).2 _)


theorem exists_fractional_dual {n m : ℕ} (lo hi : ℝ) (hle : lo ≤ hi) (v x : Fin n → Fin m → ℝ)
    (w : Fin n → ℝ) (hx : FractionalFeasible lo hi x)
    (hmax : ∀ y, FractionalFeasible lo hi y → weightedWelfare v w y ≤ weightedWelfare v w x) :
    ∃ (ξ : Fin n → ℝ) (p : Fin m → ℝ), DualFeasible v w ξ p ∧ dualObjective lo hi ξ p = weightedWelfare v w x := by
  let z (j : Fin n × Fin m) := x j.1 j.2
  let W := weightedWelfare v w x
  have hz := (interval_standardFeasible_iff lo hi z).mpr
    hx
  have hb (x : Fin n × Fin m → ℝ)
      (hr : ∀ i, intervalRhs n m lo hi i ≤ ∑ j, balancedStandardA n m i j * x j)
      (hx : ∀ j, 0 ≤ x j) : -W ≤ ∑ j, balancedStandardC v w j*x j := by
    rw [balancedStandard_cost_eq_neg_welfare]
    exact neg_le_neg (hmax _ ((interval_standardFeasible_iff lo hi x).mp ⟨hr,hx⟩))
  obtain ⟨u,hu,hcol,hval⟩ := lp_strong_duality_finite (balancedStandardA n m)
    (intervalRhs n m lo hi) (balancedStandardC v w) (-W) ⟨z,hz⟩ hb
  let ξ := potentialOfMultiplier u
  let p := priceOfMultiplier u
  have hd : DualFeasible v w ξ p := manuscript_dual_feasible_of_standard v w u hcol
  have hwidth : 0 ≤ hi-lo := sub_nonneg.mpr hle
  have hrow (i : Fin n) : rowAllowance lo hi (ξ i) ≤
      (hi : ℝ)*u (.inr (.inr i)) - lo*u (.inr (.inl i)) := by
    have hpos := mul_le_mul_of_nonneg_left (potential_posPart_le_upper u hu i) hwidth
    change (lo : ℝ) * potentialOfMultiplier u i +
      ((hi : ℝ)-lo)*max (potentialOfMultiplier u i) 0 ≤ _
    unfold potentialOfMultiplier at hpos ⊢
    linarith
  have hstd : -(∑ row, u row*intervalRhs n m lo hi row) =
      (∑ g, p g) + ∑ i, ((hi : ℝ)*u (.inr (.inr i)) - lo*u (.inr (.inl i))) := by
    simp only [p,priceOfMultiplier,Fintype.sum_sum_type,intervalRhs,mul_one,mul_neg,
      Finset.sum_neg_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
    ring
  have hdual : dualObjective lo hi ξ p ≤ W := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
    unfold dualObjective
    linarith only [h,hstd,hval]
  exact ⟨ξ,p,hd,le_antisymm hdual (dual_bounds_welfare lo hi v x w ξ p hx hd)⟩

theorem fractional_optimal_face {n m : ℕ} (lo hi : ℝ) (v x : Fin n → Fin m → ℝ) (w ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (hx : FractionalFeasible lo hi x) (hd : DualFeasible v w ξ p)
    (eqval : dualObjective lo hi ξ p = weightedWelfare v w x) : FaceSupport lo hi v x w ξ := by
  let q (i : Fin n) := rowPenalty lo hi (∑ g,x i g) (ξ i)
  let f (i : Fin n) (g : Fin m) := x i g*edgeSlack v w ξ p i g
  have hq (i) : 0 ≤ q i := rowPenalty_nonnegative (hx.2.2 i).1 (hx.2.2 i).2 _
  have hf (i g) : 0 ≤ f i g := mul_nonneg (hx.1 _ _) (edgeSlack_nonneg _ _ _ _ hd _ _)
  have hsum := fractional_dual_gap lo hi v x w ξ p hx.2.1
  rw [eqval,sub_self] at hsum
  change 0 = ∑ i, ((∑ g,f i g)+q i) at hsum
  have each (i) : (∑ g,f i g)+q i ≤ 0 := (Finset.single_le_sum (s := Finset.univ)
    (fun j _ => add_nonneg (Finset.sum_nonneg (fun g _ => hf j g)) (hq j)) (Finset.mem_univ i)).trans_eq hsum.symm
  have zero (i) : q i = 0 := by linarith only [each i,hq i,Finset.sum_nonneg (s := Finset.univ) (fun g _ => hf i g)]
  refine ⟨?_,?_,?_⟩
  · intro i g hg j
    have hsingle := Finset.single_le_sum (s := Finset.univ) (fun k _ => hf i k) (Finset.mem_univ g)
    have hzero : f i g = 0 := by linarith only [hsingle,each i,hq i,hf i g]
    have tight := (mul_eq_zero.mp hzero).resolve_left hg.ne'
    unfold edgeSlack at tight
    linarith only [tight,hd j g]
  · intro i hiξ
    have h := zero i
    simp only [q,rowPenalty,max_eq_left hiξ.le,max_eq_right (neg_nonpos.mpr hiξ.le),mul_zero,add_zero] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hiξ.ne')).symm
  · intro i hiξ
    have h := zero i
    simp only [q,rowPenalty,max_eq_right hiξ.le,max_eq_left (neg_nonneg.mpr hiξ.le),mul_zero,zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (neg_ne_zero.mpr hiξ.ne))


theorem supported_of_faceSupport {n m : ℕ} (hn : 0<n) (lo hi : ℝ) (v x : Fin n → Fin m → ℝ)
    (w ξ : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hx : FractionalFeasible lo hi x)
    (hs : FaceSupport lo hi v x w ξ) : Supported lo hi v x w := by
  classical
  have hN : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  let p := fun g : Fin m => Finset.univ.sup' hN (fun i => w i*v i g-ξ i)
  have hd : DualFeasible v w ξ p := by
    intro i g
    have h := Finset.le_sup' (s := Finset.univ) (f := fun j => w j*v j g-ξ j) (Finset.mem_univ i)
    change w i*v i g-ξ i ≤ p g at h
    linarith
  have hgap := fractional_dual_gap lo hi v x w ξ p hx.2.1
  have eint (i g) : x i g*edgeSlack v w ξ p i g = 0 := by
    by_cases hz : x i g = 0
    · rw [hz,zero_mul]
    · have hp : p g = w i*v i g-ξ i := le_antisymm (by apply Finset.sup'_le; intro j _; exact hs.1 i g (lt_of_le_of_ne (hx.1 _ _) (Ne.symm hz)) j)
        (Finset.le_sup' (fun j => w j*v j g-ξ j) (Finset.mem_univ i))
      simp [edgeSlack,hp]
  have erow (i : Fin n) : rowPenalty lo hi (∑ g,x i g) (ξ i) = 0 := by
    rcases lt_trichotomy (ξ i) 0 with h | h | h
    · simp [rowPenalty,hs.2.2 i h,max_eq_right h.le]
    · simp [rowPenalty,h]
    · simp [rowPenalty,hs.2.1 i h,max_eq_right (neg_nonpos.mpr h.le)]
  simp only [eint,erow,Finset.sum_const_zero,add_zero] at hgap
  exact ⟨hw,fun y hy => (dual_bounds_welfare lo hi v y w ξ p hy hd).trans_eq (sub_eq_zero.mp hgap)⟩

end FairDivision.FE.MixedManna.Interval
