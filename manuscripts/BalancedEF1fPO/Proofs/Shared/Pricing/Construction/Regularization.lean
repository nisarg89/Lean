import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Dual
import FairDivision.Computation.Optimization.Convexity.ParametricDualBoxSelector

/-! The manuscript's boxed quadratic price selector for a common row interval. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval

open FairDivision.Optimization

def regularized {n m : ℕ} (lo hi lam : ℝ) (z : DualPoint n m) : ℝ :=
  dualObjective lo hi z.1 z.2 + lam * dualQuadraticPenalty z

theorem regularized_midpoint {n m : ℕ} (lo hi lam : ℝ) (hle : lo ≤ hi) (hlam : 0 ≤ lam)
    (x y : DualPoint n m) :
    regularized lo hi lam (dualMidpoint x y) + lam/4 * dualQuadraticPenalty (x-y) ≤
      (regularized lo hi lam x + regularized lo hi lam y)/2 := by
  have hmidξ (i : Fin n) : (dualMidpoint x y).1 i = (x.1 i+y.1 i)/2 := by
    simp only [dualMidpoint,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hmidp (g : Fin m) : (dualMidpoint x y).2 g = (x.2 g+y.2 g)/2 := by
    simp only [dualMidpoint,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hrow (a b : ℝ) :
      rowAllowance lo hi ((a+b)/2) ≤ (rowAllowance lo hi a + rowAllowance lo hi b)/2 := by
    have hpos : max ((a+b)/2) 0 ≤ (max a 0+max b 0)/2 := by
      apply max_le
      · linarith only [le_max_left a 0,le_max_left b 0]
      · linarith only [le_max_right a 0,le_max_right b 0]
    unfold rowAllowance
    linarith only [mul_le_mul_of_nonneg_left hpos (sub_nonneg.mpr hle)]
  have hrows := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    fun i _ => hrow (x.1 i) (y.1 i)
  rw [← Finset.sum_div, Finset.sum_add_distrib] at hrows
  have hlin : dualObjective lo hi (dualMidpoint x y).1 (dualMidpoint x y).2 ≤
      (dualObjective lo hi x.1 x.2 + dualObjective lo hi y.1 y.2)/2 := by
    simp only [dualObjective,hmidξ,hmidp,← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [hrows]
  have hid : dualQuadraticPenalty (dualMidpoint x y) + (1/4:ℝ)*dualQuadraticPenalty (x-y) =
      (dualQuadraticPenalty x + dualQuadraticPenalty y)/2 := by
    simp only [dualQuadraticPenalty,hmidξ,hmidp,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
    linarith only [sum_sq_midpoint_identity x.1 y.1,sum_sq_midpoint_identity x.2 y.2]
  unfold regularized
  linarith only [hlin,congrArg (fun a : ℝ => lam*a) hid]

theorem continuous_regularized_prices {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [T2Space Θ] {n m : ℕ} (lo hi : ℝ) (hle : lo ≤ hi) (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ) (ha : ∀ i, Continuous (fun θ => α θ i))
    (V : ℝ) (hV : 0 ≤ V) (hv : ∀ θ i g, |α θ i * v i g| ≤ V)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ z : Θ → DualPoint n m, Continuous z ∧ ∀ θ,
      z θ ∈ dualFeasibleBox v (α θ) (dualBoxRadiusAt V) ∧
      (lo = 0 → ∀ i, 0 ≤ (z θ).1 i) ∧
      ∀ y ∈ dualFeasibleBox v (α θ) (dualBoxRadiusAt V),
        regularized lo hi lam (z θ) ≤ regularized lo hi lam y := by
  let Φ := fun θ => dualFeasibleBox v (α θ) (dualBoxRadiusAt V)
  let f := fun (_ : Θ) (z : DualPoint n m) => -regularized lo hi lam z
  have hcont : Continuous (fun z : DualPoint n m => regularized lo hi lam z) := by
    unfold regularized dualObjective rowAllowance dualQuadraticPenalty
    fun_prop (disch := positivity)
  have huniq (θ : Θ) : (Econlib.Optimization.argmax (f θ) (Φ θ)).Subsingleton := by
    intro x hx y hy
    by_contra hne
    have hmid : dualMidpoint x y ∈ Φ θ :=
      dualFeasibleBox_convex v (α θ) (dualBoxRadiusAt V) hx.1 hy.1
        (a := (1/2 : ℝ)) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have hxle := hx.2 hmid
    have hyle := hy.2 hmid
    change -regularized lo hi lam (dualMidpoint x y) ≤ -regularized lo hi lam x at hxle
    change -regularized lo hi lam (dualMidpoint x y) ≤ -regularized lo hi lam y at hyle
    have hs := regularized_midpoint lo hi lam hle hlam.le x y
    have hpos := mul_pos (show 0 < lam/4 by positivity)
      (dualQuadraticPenalty_pos_of_ne_zero _ (sub_ne_zero.mpr hne))
    linarith only [hpos, hs, hxle, hyle]
  obtain ⟨z,hz,hopt⟩ := continuous_unique_argmax
    ((hcont.comp continuous_snd).neg : Continuous (fun q : Θ × DualPoint n m => f q.1 q.2))
    (dualFeasibleBox_upperHemicontinuous v α ha (dualBoxRadiusAt V))
    (dualFeasibleBox_lowerHemicontinuousAt v α ha V hV hv)
    (fun θ => dualFeasibleBox_isCompact v (α θ) (dualBoxRadiusAt V))
    (fun θ => ⟨_,dualBoxCenterAt_mem v (α θ) V hV (hv θ)⟩) huniq
  refine ⟨z,hz,?_⟩
  intro θ
  have hzbox := (hopt θ).1
  have hbest (y : DualPoint n m) (hy : y ∈ Φ θ) :
      regularized lo hi lam (z θ) ≤ regularized lo hi lam y :=
    neg_le_neg_iff.mp ((hopt θ).2 hy)
  refine ⟨hzbox,?_,hbest⟩
  rintro rfl
  let c : DualPoint n m := (fun i => max ((z θ).1 i) 0, (z θ).2)
  have hR : 0 ≤ dualBoxRadiusAt V := by unfold dualBoxRadiusAt; linarith
  have hcb : c ∈ Φ θ := by
    refine ⟨?_, hzbox.2.1, ?_⟩
    · intro i
      change |max _ 0| ≤ _
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (le_abs_self _) (hzbox.1 i)) hR
    · intro i g
      exact (hzbox.2.2 i g).trans (add_le_add_left (le_max_left _ _) _)
  have hlin : dualObjective 0 hi c.1 c.2 = dualObjective 0 hi (z θ).1 (z θ).2 := by
    simp [c,dualObjective,rowAllowance]
  have hp : dualQuadraticPenalty c ≤ dualQuadraticPenalty (z θ) := by
    unfold dualQuadraticPenalty
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    change (max _ 0)^2 ≤ _
    rcases le_total 0 ((z θ).1 i) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  have hval : regularized 0 hi lam c ≤ regularized 0 hi lam (z θ) := by
    unfold regularized
    rw [hlin]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hp hlam.le) _
  have hcm : c ∈ Econlib.Optimization.argmax (f θ) (Φ θ) := by
    refine ⟨hcb, ?_⟩
    intro y hy
    exact neg_le_neg (hval.trans (hbest y hy))
  have he := huniq θ (hopt θ) hcm
  intro i
  rw [he]
  exact le_max_right _ _

theorem regularized_welfare_gap {n m : ℕ} (hn : 0 < n) (lo hi : ℤ)
    (hl : 0 ≤ lo) (hh : 0 < hi) (ha : Admissible n m lo hi)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hv : ∀ i g, |w i * v i g| ≤ V) (lam : ℝ) (hlam : 0 ≤ lam) (z : DualPoint n m)
    (hmin : ∀ y ∈ dualFeasibleBox v w (dualBoxRadiusAt V),
      regularized lo hi lam z ≤ regularized lo hi lam y) :
    ∃ A, IntegralFeasible lo hi A ∧
      (∀ x, FractionalFeasible lo hi x → weightedWelfare v w x ≤ weightedWelfare v w (integralFractional A)) ∧
      dualObjective lo hi z.1 z.2 - weightedWelfare v w (integralFractional A) ≤
        lam * ((n+m : ℕ) : ℝ) * (dualBoxRadiusAt V)^2 := by
  obtain ⟨A,ξ,p,hA,hopt,hd,_,he,hξ,hp⟩ := exists_bounded_dual hn lo hi hl hh ha v w V hV hv
  let y : DualPoint n m := (ξ,p)
  have hR : 0 ≤ dualBoxRadiusAt V := by unfold dualBoxRadiusAt; linarith
  have hy : y ∈ dualFeasibleBox v w (dualBoxRadiusAt V) := by
    refine ⟨fun i => (hξ i).trans ?_,fun g => (hp g).trans ?_,hd⟩ <;> unfold dualBoxRadiusAt <;> linarith
  have hb := dualQuadraticPenalty_le_box y (dualBoxRadiusAt V) hR hy.1 hy.2.1
  have h := regularized_objective_gap
    (fun a : DualPoint n m => dualObjective lo hi a.1 a.2) dualQuadraticPenalty
    lam _ hlam dualQuadraticPenalty_nonneg z y (hmin y hy) hb
  change dualObjective lo hi z.1 z.2 - dualObjective lo hi ξ p ≤ _ at h
  rw [he] at h
  exact ⟨A,hA,hopt,by simpa only [mul_assoc] using h⟩

end FairDivision.FE.MixedManna.Interval
