import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.Precision
import BalancedEF1fPO.Proofs.Addendum.Interval.Pricing.Construction.GridEstimates
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Rational.FiniteExactness

/-! Mathematical certification of every answer of the explicit integer interval labeling. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open Optimization CRNT.Analysis.SpernerN

/-- Optimal prices, score-maximizing allocation and least-divergence label; any ties are allowed. -/
structure VertexOptimal {n m : ℕ} (L H : ℕ) (v : Fin n → Fin m → ℝ) (V lam eta gamma delta : ℝ)
    (w : Fin n → ℝ) (z : DualPoint n m) (A : Allocation n m) (label : Fin n) : Prop where
  box : z ∈ dualFeasibleBox v w (dualBoxRadiusAt V)
  clamp : (L:ℝ) = 0 → ∀ i, 0 ≤ z.1 i
  price : ∀ y ∈ dualFeasibleBox v w (dualBoxRadiusAt V), regularized L H lam z ≤ regularized L H lam y
  feasible : IntegralFeasible L H A
  maximum : ∀ B, IntegralFeasible L H B → score H v w z.2 eta B ≤ score H v w z.2 eta A
  labelMin : ∀ i, orderedFlowDivergence (envyFlow v w gamma delta) A label ≤
    orderedFlowDivergence (envyFlow v w gamma delta) A i

theorem exact_grid_certificate {d m : ℕ} (L H V : ℕ) (hH : 0<H) (hLH : L ≤ H) (hV : 1 ≤ V)
    (had : Admissible (d+1) m L H) (v : Fin (d+1) → Fin m → ℤ) (hv : ∀ i g, (v i g).natAbs ≤ V) :
    let n := d+1
    let N := exactMesh n m H V
    let u := fun i g => (v i g:ℝ)
    let w := @vertexWeights d N (floorRat n m V)
    ∀ (z : Pt d N → DualPoint n m) (A : Pt d N → Allocation n m) (col : Pt d N → Fin n),
      (∀ p, VertexOptimal L H u V (lambdaRat n m V) (etaRat n m H V) (1/4) (deltaRat n m V) (w p) (z p) (A p) (col p)) →
      (∀ p : Pt d N, 0 < p.1 (col p)) ∧ (∀ p, ParetoOptimal L H u (integralFractional (A p))) ∧
      ∀ (c : Cell d N), (∀ i, ∃ k, col (c.vertex k) = i) → ∃ k, IntegralSolution L H u (A (c.vertex k)) := by
  classical
  let n := d+1
  have hn : 0 < n := Nat.succ_pos _
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  let N := exactMesh n m H V
  let rho : ℝ := floorRat n m V
  let delta : ℝ := deltaRat n m V
  let lam : ℝ := lambdaRat n m V
  let eta : ℝ := etaRat n m H V
  let kap : ℝ := kappaRat n m H V
  let chi : ℝ := chiRat n m V
  let K := dualBoxRadiusAt (V:ℝ)
  let D := ((n+m:ℕ):ℝ)*K^2
  let P := bonusBound n H K
  let u := fun i g => (v i g:ℝ)
  let w := @vertexWeights d N rho
  have hu (i g) : |u i g| ≤ V := by
    change |(v i g:ℝ)| ≤ V
    exact_mod_cast (by simpa using (Int.ofNat_le.mpr (hv i g)) : |v i g| ≤ (V:ℤ))
  have hrw : rho = supportFloor n m V (1/4) := by simp [rho,floorRat,supportFloor]
  obtain ⟨hd,hsm,hfair,hpo⟩ := exact_precision hn m V
  rw [← hrw] at hfair hpo
  change 0<delta at hd
  have hV0 : (0:ℝ) ≤ V := by positivity
  have hgamma : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨hr,hr1,hmargin⟩ := supportFloor_margin (m := m) hn V (1/4) delta hV0 hgamma hd.le
    (hsm.trans (min_le_right _ _))
  rw [← hrw] at hr hr1 hmargin
  have hN : 0 < N := Rat.pos _
  have hS (p : Pt d N) : w p ∈ stdSimplex ℝ (Fin n) ∧ ∀ i, rho ≤ w p i :=
    shifted_weight_simplex rho hr.le hr1.le (latticeWeight hN p)
  have hb (p : Pt d N) (i : Fin n) := simplex_coordinate_bounds ⟨w p,(hS p).1⟩ i
  have hvw (p : Pt d N) (i g) : |w p i * u i g| ≤ V := by
    rw [abs_mul,abs_of_nonneg (hb p i).1]
    exact (mul_le_mul_of_nonneg_left (hu i g) (hb p i).1).trans (by simpa using mul_le_mul_of_nonneg_right (hb p i).2 hV0)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 ≤ K := by dsimp [K,dualBoxRadiusAt]; positivity
  have hP : 1 ≤ P := by dsimp [P,bonusBound]; apply le_add_of_nonneg_right; positivity
  have eLam : lam = delta/(4*(1+D)) := by simp [lam,lambdaRat,delta,D,K,dualBoxRadiusAt]
  have eEta : eta = delta/(4*P) := by simp [eta,etaRat,delta,P,K,dualBoxRadiusAt,bonusBound]
  have eKap : kap = eta*delta/4 := by simp [eta,delta,kap,kappaRat]
  have eChi : chi = delta/n := by simp [chi,chiRat,delta]
  have hl : 0 < lam := by rw [eLam]; positivity
  have he : 0 < eta := by rw [eEta]; positivity
  have hk : 0 < kap := by rw [eKap]; positivity
  have hc : 0 < chi := by rw [eChi]; positivity
  have heP : eta*P = delta/4 := by rw [eEta]; field_simp
  have hlD : lam*D ≤ delta/4 := by
    have eq : lam*(1+D)=delta/4 := by rw [eLam]; field_simp
    linarith only [eq,hl]
  have he1 : eta ≤ 1 := by
    rw [eEta]
    apply (div_le_one (by positivity)).2
    linarith only [hP,hsm.trans (min_le_left _ _)]
  have hkap : kap ≤ delta/4 := by rw [eKap]; linarith only [mul_le_mul_of_nonneg_right he1 hd.le]
  have heqk : 2*kap/eta = delta/2 := by rw [eKap]; field_simp; ring
  have hchi : (n:ℝ)*chi = delta := by rw [eChi]; field_simp
  dsimp only
  intro z A col data
  let sc p := score H u (w p) (z p).2 eta
  let div p := orderedFlowDivergence (envyFlow u (w p) (1/4) delta)
  have close := grid_estimates L H hLH (V:ℚ) (lambdaRat n m V) (etaRat n m H V) (1/4)
    (kappaRat n m H V) (chiRat n m V) (by positivity) (by dsimp only [lam] at hl; exact_mod_cast hl) (by dsimp only [eta] at he; exact_mod_cast he.le)
    (by norm_num) (by dsimp only [kap] at hk; exact_mod_cast hk) (by dsimp only [chi] at hc; exact_mod_cast hc) u (by simpa using hu) rho delta hr.le hr1.le z
    (fun p => by convert (data p).box using 2 <;> norm_num [u,rho,n,exactMesh] <;> rfl) (fun p y hy => (data p).price y (by convert hy using 2 <;> norm_num [u,rho,n,exactMesh] <;> rfl))
  have loss (p : Pt d N) : WelfareLossAtMost L H u (w p) (A p) (delta/4) := by
    have hopt := near_score_bounds hn L H hH had u (w p) V hV0 (hvw p) lam eta 0 hl.le he.le (z p)
      (data p).box (data p).price (A p) (data p).feasible (fun C hC => by simpa using (data p).maximum C hC)
    intro x hx
    have h := hopt.1 x hx
    change _ ≤ _ + eta*P+0 at h
    linarith only [heP,h]
  have po (p : Pt d N) := exact_pareto_integer hn L H had v V hv (A p) (data p).feasible (w p) rho
    (delta/4) hr (hS p).2 hpo (loss p)
  refine ⟨?_,po,?_⟩
  · intro p
    by_contra hnpos
    have hzero := Nat.eq_zero_of_not_pos hnpos
    have hwi : w p (col p) = rho := by simp [w,vertexWeights,realize,hzero]
    have hpos := outside_divergence hn L H u ⟨_,(hS p).1⟩ V rho (1/4) delta hV0 hu hr.le hgamma.le hd.le
      (hS p).2 hmargin (A p) (data p).feasible (loss p) (col p) hwi
    change 0<div p (A p) (col p) at hpos
    have hsum := Finset.sum_pos (s := (Finset.univ : Finset (Fin n))) (f := div p (A p))
      (fun j _ => hpos.trans_le ((data p).labelMin j)) ⟨0,Finset.mem_univ _⟩
    exact (ne_of_gt hsum) (sum_orderedFlowDivergence_eq_zero _ _)
  · intro c hfull
    choose k hkCol using hfull
    let pt (i : Fin n) := c.vertex (k i)
    let B (i : Fin n) := A (pt i)
    let p := c.vertex 0
    have scClose (i : Fin n) (X : Allocation n m) : |sc p X-sc (pt i) X| ≤ kap/2 := (close c 0 (k i) X).1
    have dvClose (i j : Fin n) : |div p (B i) j-div (pt i) (B i) j| ≤ chi/2 := by
      convert (close c 0 (k i) (B i)).2 j using 2 <;> norm_num [div,p,pt,w,chi,N,n,exactMesh] <;> rfl
    have near (i : Fin n) (Y : Allocation n m) (hY : IntegralFeasible L H Y) : sc p Y ≤ sc p (B i)+kap := by
      have hy := (data (pt i)).maximum Y hY
      change sc (pt i) Y ≤ sc (pt i) (B i) at hy
      linarith only [hy,(abs_le.mp (scClose i Y)).2,(abs_le.mp (scClose i (B i))).1]
    let T := Finset.univ.image B
    have hT : T.Nonempty := ⟨B 0,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have idx (X) (h : X ∈ T) : ∃ i, B i=X := by simpa [T] using h
    have hsl (i) := (near_score_bounds hn L H hH had u (w p) V hV0 (hvw p) lam eta kap hl.le he.le (z p)
      (data p).box (data p).price (B i) (data (pt i)).feasible (near i)).2
    obtain ⟨beta,hprice⟩ := common_comparison L H hH u (w p) (z p).1 (z p).2 eta kap (3*delta/4)
      he (by positivity) (data p).box.2.2 (fun h => (data p).clamp (by exact_mod_cast h)) T hT
      (fun X hx => by obtain ⟨i,rfl⟩ := idx X hx; exact (data (pt i)).feasible)
      (fun X hx => by obtain ⟨i,rfl⟩ := idx X hx; exact near i)
      (fun X hx j => by
        obtain ⟨i,rfl⟩ := idx X hx
        have hx := hsl i j
        change _ ≤ lam*((n+m:ℕ):ℝ)*K^2+eta*P+kap at hx
        dsimp [D] at hlD
        linarith only [hx,hlD,heP,hkap])
    have hpr (a i j : Fin n) : w p i*envyResidual u (B a) i j ≤ beta j-beta i+2*delta := by
      obtain ⟨C,G,hC,hG,hle⟩ := hprice (B a) (Finset.mem_image_of_mem _ (Finset.mem_univ a)) i j
      have h := mul_le_mul_of_nonneg_left ((envyResidual_is_min u (B a) i j).2 C G hC hG) (hb p i).1
      linarith only [hle,h,heqk]
    obtain ⟨a,hdel⟩ := exists_fair_vertex_of_near_min_labels hn u (w p) beta rho (1/4) delta chi hr hgamma.le hd.le hc.le
      (hS p).2 B hpr (fun a j => by
        have hm := (data (pt a)).labelMin j
        have hcol : col (pt a) = a := hkCol a
        rw [hcol] at hm
        change div (pt a) (B a) a ≤ div (pt a) (B a) j at hm
        change div p (B a) a ≤ div p (B a) j+chi
        linarith only [hm,(abs_le.mp (dvClose a a)).2,(abs_le.mp (dvClose a j)).1])
    rw [hchi,show 2*delta+delta=3*delta by ring] at hdel
    exact ⟨k a,(data (pt a)).feasible,exact_deletions_integer v (B a) _ hfair hdel,po (pt a)⟩

end FairDivision.FE.MixedManna.Interval
