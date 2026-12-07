import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.ComputableMesh

/-! Comparing the actual score and label divergence at every pair of vertices in the explicit rational grid. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open Optimization CRNT.Analysis.SpernerN

theorem grid_estimates {d m : ℕ} (L H : ℕ) (hLH : L ≤ H) (V lam eta gamma kappa chi : ℚ)
    (hV : 0 ≤ V) (hl : 0 < lam) (he : 0 ≤ eta) (hg : 0 ≤ gamma) (hk : 0 < kappa) (hc : 0 < chi)
    (v : Fin (d+1) → Fin m → ℝ) (hv : ∀ i g, |v i g| ≤ (V:ℝ))
    (rho delta : ℝ) (hr : 0 ≤ rho) (hr1 : ((d+1:ℕ):ℝ)*rho ≤ 1) :
    let N := (labelSlopes (d+1) m H V lam eta gamma).mesh lam kappa chi
    let w := @vertexWeights d N rho
    ∀ (z : Pt d N → DualPoint (d+1) m),
    (∀ p, z p ∈ dualFeasibleBox v (w p) (dualBoxRadiusAt V)) →
    (∀ p y, y ∈ dualFeasibleBox v (w p) (dualBoxRadiusAt V) → regularized L H lam (z p) ≤ regularized L H lam y) →
    ∀ (c : Cell d N) (a b : Fin (d+1)) (A : Allocation (d+1) m),
      |score H v (w (c.vertex a)) (z (c.vertex a)).2 eta A -
        score H v (w (c.vertex b)) (z (c.vertex b)).2 eta A| ≤ (kappa:ℝ)/2 ∧
      ∀ i, |orderedFlowDivergence (envyFlow v (w (c.vertex a)) gamma delta) A i -
        orderedFlowDivergence (envyFlow v (w (c.vertex b)) gamma delta) A i| ≤ (chi:ℝ)/2 := by
  let n := d+1
  let a := labelSlopes n m H V lam eta gamma
  let N := a.mesh lam kappa chi
  let w := @vertexWeights d N rho
  let e := a.priceError kappa
  obtain ⟨hN,hep,hs,hq,hscore,hdiv⟩ := mesh_inequalities a (labelSlopes_nonnegative _ _ _ _ _ _ _ hV hl.le he hg) lam kappa chi hl hk hc
  change 0 < N at hN
  change 0 < e at hep
  let h := (1:ℝ)/N
  let K := dualBoxRadiusAt (V:ℝ)
  let s := 2*K*((n:ℝ)*m*V)*h
  have hV' : (0:ℝ) ≤ V := by exact_mod_cast hV
  have hl' : (0:ℝ) < lam := by exact_mod_cast hl
  have he' : (0:ℝ) ≤ eta := by exact_mod_cast he
  have hg' : (0:ℝ) ≤ gamma := by exact_mod_cast hg
  have he0 : (0:ℝ) ≤ e := by exact_mod_cast hep.le
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hval (p : Pt d N) (i g) : |w p i*v i g| ≤ (V:ℝ) := by
    let x := latticeWeight hN p
    have hw := shifted_weight_simplex rho hr hr1 x
    have hi := simplex_coordinate_bounds ⟨_,hw.1⟩ i
    rw [abs_mul,abs_of_nonneg (show 0 ≤ w p i from hi.1)]
    exact (mul_le_mul_of_nonneg_left (hv i g) hi.1).trans (by simpa using mul_le_mul_of_nonneg_right hi.2 hV')
  have cast {x y : ℚ} (hxy : x ≤ y) : (x:ℝ) ≤ (y:ℝ) := by exact_mod_cast hxy
  have hsr : s ≤ (e:ℝ)/2 := by
    change (2*(4*V+1)*(n*m*V))*((1:ℚ)/N) ≤ e/2 at hs
    dsimp only [s,K,dualBoxRadiusAt,h]
    have hc₁ := cast hs
    push_cast at hc₁
    exact hc₁
  have hqr : 4*priceObjectiveSlope n m H K lam*s ≤ (lam:ℝ)*((e:ℝ)/2)^2 := by
    change 4*(m+n*H+2*lam*(4*V+1)*(n+m))*((2*(4*V+1)*(n*m*V))*((1:ℚ)/N)) ≤ lam*(e/2)^2 at hq
    dsimp only [s,K,priceObjectiveSlope,dualBoxRadiusAt,h]
    have hc₂ := cast hq
    push_cast at hc₂
    exact hc₂
  dsimp only
  intro z hz ho c k l A
  let p := c.vertex k
  let q := c.vertex l
  have hw (i) : |w p i-w q i| ≤ h := shifted_cell_distance hN rho hr hr1 c k l i
  have hc' := selected_prices_close v w V L H lam h e hV' (by positivity) (by exact_mod_cast hLH) hl' hh he0 hv hval p q
    (fun i => (abs_sub_comm _ _).le.trans (hw i)) z hz ho hsr hqr
  refine ⟨(score_close H v V hV' hv _ _ h hh hw _ _ e he0 hc'.2 eta he' A).trans ?_, fun i =>
    (divergence_close v V hV' hv _ _ h hh hw gamma delta hg' A i).trans ?_⟩
  · change (m*V)*((1:ℚ)/N)+eta*(2*n*H^2)*e ≤ kappa/2 at hscore
    dsimp only [h]
    rw [← mul_assoc (eta:ℝ)]
    have hc₃ := cast hscore
    push_cast at hc₃
    exact hc₃
  · change (2*n*(2*m*V+2*gamma))*((1:ℚ)/N) ≤ chi/2 at hdiv
    have hc₄ := cast hdiv
    push_cast at hc₄
    exact hc₄

end FairDivision.FE.MixedManna.Interval
