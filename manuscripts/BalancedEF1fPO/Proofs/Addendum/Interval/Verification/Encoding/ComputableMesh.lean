import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.PriceModulus
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.LabelModulus

/-! A rationally specified Kuhn mesh for the actual selected prices and vertex labels. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open Optimization CRNT.Analysis.SpernerN

/-- Slopes for repair, the objective, welfare, the price bonus, and divergence respectively. -/
structure LabelSlopes where
  repair : ℚ
  objective : ℚ
  welfare : ℚ
  bonus : ℚ
  divergence : ℚ

def LabelSlopes.nonnegative (a : LabelSlopes) : Prop :=
  0 ≤ a.repair ∧ 0 ≤ a.objective ∧ 0 ≤ a.welfare ∧ 0 ≤ a.bonus ∧ 0 ≤ a.divergence

def labelSlopes (n m H : ℕ) (V lam eta gamma : ℚ) : LabelSlopes :=
  let K := 4*V+1
  ⟨2*K*(n*m*V),m+n*H+2*lam*K*(n+m),m*V,eta*(2*n*H^2),2*n*(2*m*V+2*gamma)⟩

def LabelSlopes.priceError (a : LabelSlopes) (kappa : ℚ) := kappa / (4*(1+a.bonus))

def LabelSlopes.radius (a : LabelSlopes) (lam kappa chi : ℚ) :=
  let e := a.priceError kappa
  min (e/(2*(1+a.repair))) (min (lam*(e/2)^2/(4*(1+a.objective)*(1+a.repair)))
    (min (kappa/(4*(1+a.welfare))) (chi/(2*(1+a.divergence)))))

def LabelSlopes.mesh (a : LabelSlopes) (lam kappa chi : ℚ) :=
  (a.radius lam kappa chi).den

theorem labelSlopes_nonnegative (n m H : ℕ) (V lam eta gamma : ℚ)
    (hv : 0 ≤ V) (hl : 0 ≤ lam) (he : 0 ≤ eta) (hg : 0 ≤ gamma) :
    (labelSlopes n m H V lam eta gamma).nonnegative := by
  dsimp [LabelSlopes.nonnegative,labelSlopes]
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem mesh_inequalities (a : LabelSlopes) (ha : a.nonnegative) (lam kappa chi : ℚ)
    (hl : 0 < lam) (hk : 0 < kappa) (hc : 0 < chi) :
    let N := a.mesh lam kappa chi
    let h := (1:ℚ)/N
    let e := a.priceError kappa
    0 < N ∧ 0 < e ∧ a.repair*h ≤ e/2 ∧ 4*a.objective*(a.repair*h) ≤ lam*(e/2)^2 ∧
      a.welfare*h+a.bonus*e ≤ kappa/2 ∧ a.divergence*h ≤ chi/2 := by
  let r := a.radius lam kappa chi
  let e := a.priceError kappa
  let h := (1:ℚ)/r.den
  obtain ⟨hR,hL,hW,hB,hD⟩ := ha
  have he : 0 < e := by dsimp [e,LabelSlopes.priceError]; positivity
  have hr : 0 < r := by
    dsimp [r,LabelSlopes.radius]
    change 0 < min (e/(2*(1+a.repair))) (min (lam*(e/2)^2/(4*(1+a.objective)*(1+a.repair))) _)
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hh : 0 < h := by dsimp [h]; positivity
  have hrn : (1:ℤ) ≤ r.num := by have := Rat.num_pos.mpr hr; omega
  have hhr : h ≤ r := by
    calc
      h ≤ (r.num:ℚ)/r.den := div_le_div_of_nonneg_right (by exact_mod_cast hrn) (by positivity)
      _ = _ := Rat.num_div_den r
  have hr₁ := hhr.trans (min_le_left _ _)
  have hr₂ := (hhr.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr₃ := ((hhr.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr₄ := ((hhr.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  change h ≤ e/(2*(1+a.repair)) at hr₁
  change h ≤ lam*(e/2)^2/(4*(1+a.objective)*(1+a.repair)) at hr₂
  change h ≤ kappa/(4*(1+a.welfare)) at hr₃
  change h ≤ chi/(2*(1+a.divergence)) at hr₄
  have hb : e*(4*(1+a.bonus)) = kappa := by dsimp [e,LabelSlopes.priceError]; field_simp
  refine ⟨r.pos,he,?_,?_,?_,?_⟩
  · change a.repair*h ≤ e/2
    linarith only [(le_div_iff₀ (by positivity)).mp hr₁,hh]
  · change 4*a.objective*(a.repair*h) ≤ lam*(e/2)^2
    nlinarith only [(le_div_iff₀ (by positivity)).mp hr₂,hh, mul_nonneg hL hh.le,mul_nonneg hR hh.le]
  · change a.welfare*h + a.bonus*e ≤ kappa/2
    linarith only [(le_div_iff₀ (by positivity)).mp hr₃,hb,hh,he]
  · change a.divergence*h ≤ chi/2
    linarith only [(le_div_iff₀ (by positivity)).mp hr₄,hh]

theorem shifted_cell_distance {d N : ℕ} (hN : 0<N) (rho : ℝ) (hr : 0 ≤ rho)
    (hr1 : ((d+1:ℕ):ℝ)*rho ≤ 1) (c : Cell d N) (a b i : Fin (d+1)) :
    |vertexWeights rho (c.vertex a) i-vertexWeights rho (c.vertex b) i| ≤ (1:ℝ)/N := by
  have hdist := (dist_le_pi_dist (realize (c.vertex a)) (realize (c.vertex b)) i).trans (cell_vertex_dist_le hN c a b)
  change |realize (c.vertex a) i-realize (c.vertex b) i| ≤ 1/N at hdist
  let f := 1-((d+1:ℕ):ℝ)*rho
  have hf : 0 ≤ f := sub_nonneg.mpr hr1
  have hf1 : f ≤ 1 := by dsimp [f]; linarith only [mul_nonneg (show (0:ℝ)≤(d+1:ℕ) by positivity) hr]
  change |(rho+f*realize (c.vertex a) i)-(rho+f*realize (c.vertex b) i)| ≤ _
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hf]
  exact (mul_le_mul_of_nonneg_left hdist hf).trans (by simpa using mul_le_mul_of_nonneg_right hf1 (show 0 ≤ (1:ℝ)/N by positivity))

end FairDivision.FE.MixedManna.Interval
