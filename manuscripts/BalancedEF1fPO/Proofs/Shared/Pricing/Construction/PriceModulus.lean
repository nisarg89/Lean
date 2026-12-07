import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.Regularization

/-! An explicit rational inverse modulus for the original regularized interval-quota price selector. -/

set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open Optimization

def CoordinateClose {n m : ℕ} (s : ℝ) (z y : DualPoint n m) : Prop :=
  (∀ i, |z.1 i - y.1 i| ≤ s) ∧ (∀ g, |z.2 g - y.2 g| ≤ s)

def priceObjectiveSlope (n m : ℕ) (hi K lam : ℝ) : ℝ :=
  m+(n:ℝ)*hi+2*lam*K*((n:ℝ)+m)

theorem objective_close {n m : ℕ} (lo hi K lam s : ℝ) (hlo : 0 ≤ lo) (hle : lo ≤ hi)
    (hK : 0 ≤ K) (hlam : 0 ≤ lam) (hs : 0 ≤ s) (z y : DualPoint n m)
    (hz : (∀ i, |z.1 i| ≤ K) ∧ (∀ g, |z.2 g| ≤ K))
    (hy : (∀ i, |y.1 i| ≤ K) ∧ (∀ g, |y.2 g| ≤ K)) (hc : CoordinateClose s z y) :
    |regularized lo hi lam z - regularized lo hi lam y| ≤ priceObjectiveSlope n m hi K lam * s := by
  have sumBound {d : ℕ} (f q : Fin d → ℝ) (a : ℝ) (ha : ∀ i, |f i - q i| ≤ a) :
      |(∑ i, f i) - ∑ i, q i| ≤ (d:ℝ)*a := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |f i-q i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, a := Finset.sum_le_sum fun i _ => ha i
      _ = _ := by simp
  have row (a b : ℝ) (hab : |a-b| ≤ s) : |rowAllowance lo hi a-rowAllowance lo hi b| ≤ hi*s := calc
    _ = |lo*(a-b)+(hi-lo)*(max a 0-max b 0)| := by unfold rowAllowance; congr 1; ring
    _ ≤ |lo*(a-b)|+|(hi-lo)*(max a 0-max b 0)| := abs_add_le _ _
    _ = lo*|a-b|+(hi-lo)*|max a 0-max b 0| := by rw [abs_mul,abs_mul,abs_of_nonneg hlo,abs_of_nonneg (sub_nonneg.mpr hle)]
    _ ≤ lo*s+(hi-lo)*s := add_le_add (mul_le_mul_of_nonneg_left hab hlo)
      (mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs a b 0).trans hab) (sub_nonneg.mpr hle))
    _ = _ := by ring
  have square (a b : ℝ) (ha : |a| ≤ K) (hb : |b| ≤ K) (hab : |a-b| ≤ s) :
      |a^2-b^2| ≤ (2*K)*s := calc
    _ = |(a+b)*(a-b)| := by congr 1 <;> ring
    _ = |a+b| * |a-b| := abs_mul _ _
    _ ≤ (2*K)*s := mul_le_mul ((abs_add_le a b).trans (by linarith)) hab (abs_nonneg _) (by positivity)
  have hlin := sumBound z.2 y.2 s hc.2
  have hrow := sumBound _ _ (hi*s) (fun i => row _ _ (hc.1 i))
  have hs1 := sumBound _ _ (2*K*s) (fun i => square _ _ (hz.1 i) (hy.1 i) (hc.1 i))
  have hs2 := sumBound _ _ (2*K*s) (fun g => square _ _ (hz.2 g) (hy.2 g) (hc.2 g))
  have hadd (a b c d B C : ℝ) (h : |a-b| ≤ B) (h' : |c-d| ≤ C) : |(a+c)-(b+d)| ≤ B+C := by
    rw [show (a+c)-(b+d) = (a-b)+(c-d) by ring]
    exact (abs_add_le _ _).trans (add_le_add h h')
  have hd := hadd _ _ _ _ _ _ hlin hrow
  have hq := hadd _ _ _ _ _ _ hs1 hs2
  have hm : |lam*dualQuadraticPenalty z-lam*dualQuadraticPenalty y| ≤
      lam*((n:ℝ)*(2*K*s)+(m:ℝ)*(2*K*s)) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left hq hlam
  apply (hadd _ _ _ _ _ _ hd hm).trans
  dsimp [priceObjectiveSlope]
  ring_nf
  exact le_rfl

theorem repair_close {Θ : Type*} {n m : ℕ} (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (V h : ℝ) (hV : 0 ≤ V) (hh : 0 ≤ h) (hv : ∀ i g, |v i g| ≤ V)
    (t u : Θ) (ht : ∀ i, |α u i - α t i| ≤ h)
    (z : DualPoint n m) (hz : z ∈ dualFeasibleBox v (α t) (dualBoxRadiusAt V)) :
    CoordinateClose (2 * dualBoxRadiusAt V * ((n:ℝ)*m*V) * h)
      (repairDualPointAt v α V t u z) z := by
  let K := dualBoxRadiusAt V
  let d := dualRhsDistance v α t u
  let μ := dualMixRatio d
  have hd : 0 ≤ d := dualRhsDistance_nonneg _ _ _ _
  have hμ : 0 ≤ μ := dualMixRatio_nonneg _ hd
  have hμd : μ ≤ d := by
    change d/(1+d) ≤ d
    apply (div_le_iff₀ (by linarith only [hd])).2
    nlinarith only [sq_nonneg d]
  have hD : d ≤ (n:ℝ)*m*V*h := calc
    d ≤ ∑ _ : Fin n, ∑ _ : Fin m, h*V := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro g _
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (ht i) (hv i g) (abs_nonneg _) hh
    _ = _ := by simp; ring
  have hK : 0 ≤ K := by dsimp [K,dualBoxRadiusAt]; linarith
  have term (a : ℝ) (ha : |a| ≤ K) :
      |(1-μ)*a+μ*(K/2)-a| ≤ 2*K*((n:ℝ)*m*V)*h := calc
    _ = |μ*(K/2-a)| := by congr 1 <;> ring
    _ = μ*|K/2-a| := by rw [abs_mul,abs_of_nonneg hμ]
    _ ≤ ((n:ℝ)*m*V*h)*(2*K) := by
      apply mul_le_mul (hμd.trans hD) _ (abs_nonneg _) (by positivity)
      have hp : |K/2| = K/2 := abs_of_nonneg (by positivity)
      rw [abs_sub_comm]
      exact (abs_sub a (K/2)).trans (by linarith)
    _ = _ := by ring
  exact ⟨fun i => term (z.1 i) (hz.1 i), fun g => term (z.2 g) (hz.2.1 g)⟩

/-- Given a desired price accuracy e, the two inequalities on s are rational conditions on the
weight distance and the input. The larger allowance for the square term uses the midpoint alone. -/
theorem selected_prices_close {Θ : Type*} {n m : ℕ} (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (V lo hi lam h e : ℝ) (hV : 0 ≤ V) (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hlam : 0 < lam)
    (hh : 0 ≤ h) (he : 0 ≤ e) (hv : ∀ i g, |v i g| ≤ V) (hwa : ∀ t i g, |α t i * v i g| ≤ V)
    (t u : Θ) (ht : ∀ i, |α u i - α t i| ≤ h)
    (z : Θ → DualPoint n m) (hbox : ∀ a, z a ∈ dualFeasibleBox v (α a) (dualBoxRadiusAt V))
    (hopt : ∀ a y, y ∈ dualFeasibleBox v (α a) (dualBoxRadiusAt V) →
      regularized lo hi lam (z a) ≤ regularized lo hi lam y)
    (hs : 2*dualBoxRadiusAt V*((n:ℝ)*m*V)*h ≤ e/2)
    (hq : 4*priceObjectiveSlope n m hi (dualBoxRadiusAt V) lam *
      (2*dualBoxRadiusAt V*((n:ℝ)*m*V)*h) ≤ lam*(e/2)^2) :
    CoordinateClose e (z t) (z u) := by
  let K := dualBoxRadiusAt V
  let s := 2*K*((n:ℝ)*m*V)*h
  let L := priceObjectiveSlope n m hi K lam
  let r := fun a b => repairDualPointAt v α V a b (z a)
  have hK : 0 ≤ K := by dsimp [K,dualBoxRadiusAt]; linarith
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have rb (a b : Θ) := repairDualPointAt_mem v α V hV hwa a b (z a) (hbox a)
  have move (a b : Θ) (hab : ∀ i, |α b i-α a i| ≤ h) : CoordinateClose s (r a b) (z a) :=
    repair_close v α V h hV hh hv a b hab _ (hbox a)
  have diff (a b : Θ) (hab : ∀ i, |α b i-α a i| ≤ h) :
      regularized lo hi lam (r a b) ≤ regularized lo hi lam (z a)+L*s := by
    have h := objective_close lo hi K lam s hlo hle hK hlam.le hs0 (r a b) (z a)
      ⟨(rb a b).1,(rb a b).2.1⟩ ⟨(hbox a).1,(hbox a).2.1⟩ (move a b hab)
    exact (sub_le_iff_le_add'.mp (abs_le.mp h).2)
  have rev := diff u t (fun i => (abs_sub_comm _ _).le.trans (ht i))
  have hnear : regularized lo hi lam (r t u) ≤ regularized lo hi lam (z u)+2*(L*s) := by
    linarith only [diff t u ht,rev,hopt t (r u t) (rb u t)]
  have mid := dualFeasibleBox_convex v (α u) K (hbox u) (rb t u)
    (a := (1/2:ℝ)) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have hm := hopt u _ mid
  change regularized lo hi lam (z u) ≤ regularized lo hi lam (dualMidpoint (z u) (r t u)) at hm
  have hstr := regularized_midpoint lo hi lam hle hlam.le (z u) (r t u)
  have hsum : lam*dualQuadraticPenalty (z u-r t u) ≤ lam*(e/2)^2 := by
    change 4*L*s ≤ _ at hq
    linarith only [hm,hstr,hnear,hq]
  have pen := (mul_le_mul_iff_right₀ hlam).mp hsum
  let d := z u-r t u
  have hξ : 0 ≤ ∑ i, (d.1 i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp : 0 ≤ ∑ g, (d.2 g)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change (∑ i, (d.1 i)^2)+(∑ g, (d.2 g)^2) ≤ (e/2)^2 at pen
  have one {a : ℝ} (ha : a^2 ≤ (e/2)^2) : |a| ≤ e/2 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa using ha)
  have triangle (x y z0 : ℝ) (h1 : |x-y| ≤ s) (h2 : |x-z0| ≤ e/2) : |y-z0| ≤ e := by
    have hh := abs_sub_le y x z0
    rw [abs_sub_comm y x] at hh
    change s ≤ e/2 at hs
    linarith
  constructor
  · intro i
    apply triangle _ _ _ ((move t u ht).1 i)
    rw [abs_sub_comm]
    apply one
    have hx := Finset.single_le_sum (s := Finset.univ) (f := fun i => (d.1 i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    change (d.1 i)^2 ≤ _
    linarith
  · intro g
    apply triangle _ _ _ ((move t u ht).2 g)
    rw [abs_sub_comm]
    apply one
    have hx := Finset.single_le_sum (s := Finset.univ) (f := fun g => (d.2 g)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ g)
    change (d.2 g)^2 ≤ _
    linarith

end FairDivision.FE.MixedManna.Interval
