import BalancedEF1fPO.Proofs.Shared.Verification.Rational.FiniteWitness
import FairDivision.Finite.ExactFairness.RecolorWelfare

/-! Uniform score and divergence changes for the addendum's own allocation at each vertex. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open Optimization

theorem prefix_close {m : ℕ} (p q : Fin m → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ g, |p g-q g| ≤ s) (X : Finset (Fin m)) (k : ℕ) :
    |prefixBest p X k-prefixBest q X k| ≤ (k:ℝ)*s := by
  have one (a b : Fin m → ℝ) (hab : ∀ g, a g-b g ≤ s) :
      prefixBest a X k ≤ prefixBest b X k+k*s := by
    unfold prefixBest
    apply Finset.sup'_le
    intro T hT
    have hsum := Finset.sum_le_sum (s := T) (fun g _ => hab g)
    rw [Finset.sum_sub_distrib] at hsum
    simp only [Finset.sum_const,nsmul_eq_mul] at hsum
    have hc : T.card ≤ k := (Finset.mem_filter.mp hT).2
    have hb : ∑ g ∈ T, b g ≤ (prefixCandidates X k).sup' (prefixCandidates_nonempty X k) (fun S => ∑ g ∈ S, b g) :=
      Finset.le_sup' (fun S => ∑ g ∈ S, b g) hT
    linarith only [hb,hsum,mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ k by exact_mod_cast hc) hs]
  apply abs_le.mpr
  constructor
  · have hneg := one q p (fun g => by linarith only [(abs_le.mp (h g)).1])
    linarith
  · linarith only [one p q (fun g => (abs_le.mp (h g)).2)]


theorem score_close {n m : ℕ} (H : ℕ) (v : Fin n → Fin m → ℝ) (V : ℝ)
    (hV : 0 ≤ V) (hv : ∀ i g, |v i g| ≤ V) (w w' : Fin n → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hw : ∀ i, |w i-w' i| ≤ h) (p q : Fin m → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hp : ∀ g, |p g-q g| ≤ s) (eta : ℝ) (he : 0 ≤ eta) (A : Allocation n m) :
    |score H v w p eta A-score H v w' q eta A| ≤ (m:ℝ)*V*h+eta*(2*n*H^2*s) := by
  have sumBound {α : Type} (T : Finset α) (f u : α → ℝ) (b : ℝ) (hb : ∀ j∈T, |f j-u j| ≤ b) :
      |(∑ j ∈ T,f j)-∑ j ∈ T,u j| ≤ (T.card:ℝ)*b := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_sum hb)
  have welfare : |weightedWelfare v w (integralFractional A)-weightedWelfare v w' (integralFractional A)| ≤ (m:ℝ)*V*h := by
    rw [weightedWelfare_integral_sum_items,weightedWelfare_integral_sum_items]
    have hdel (g : Fin m) : |w (A g)*v (A g) g - w' (A g)*v (A g) g| ≤ h*V := by
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (hw _) (hv _ _) (abs_nonneg _) hh
    simpa [mul_assoc,mul_comm h V] using sumBound Finset.univ (fun g => w (A g)*v (A g) g) (fun g => w' (A g)*v (A g) g) (h*V) (fun g _ => hdel g)
  have rank (i : Fin n) (r : ℕ) (hr : r ∈ Finset.range H) :
      |(prefixBest p (bundle A i) (r+1)+prefixBest (fun g => -p g) (bundle A i) (r+1))-
        (prefixBest q (bundle A i) (r+1)+prefixBest (fun g => -q g) (bundle A i) (r+1))| ≤ 2*H*s := by
    have hneg (g : Fin m) : |(-p g)-(-q g)| ≤ s := by rw [show -p g- -q g = -(p g-q g) by ring,abs_neg]; exact hp g
    have h1 := prefix_close _ _ s hs hp (bundle A i) (r+1)
    have h2 := prefix_close _ _ s hs hneg (bundle A i) (r+1)
    have h3 : (↑(r+1):ℝ)*s ≤ (H:ℝ)*s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hr)) hs
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith only [h1,h2,h3])
  let F (a : Fin m → ℝ) (i : Fin n) (r : ℕ) := prefixBest a (bundle A i) (r+1)+prefixBest (fun g => -a g) (bundle A i) (r+1)
  let G (a : Fin m → ℝ) (i : Fin n) := ∑ r ∈ Finset.range H, F a i r
  have per (i : Fin n) : |G p i-G q i| ≤ (H:ℝ)*(2*H*s) := by
    simpa only [Finset.card_range] using sumBound (Finset.range H) (F p i) (F q i) (2*H*s) (rank i)
  have hper : |prefixPotential H p A-prefixPotential H q A| ≤ (n:ℝ)*(H*(2*H*s)) := by
    simpa only [prefixPotential,G,F,Finset.card_univ,Fintype.card_fin] using sumBound Finset.univ (G p) (G q) _ (fun i _ => per i)
  unfold score
  rw [add_sub_add_comm,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg he]
  exact add_le_add welfare ((mul_le_mul_of_nonneg_left hper he).trans (le_of_eq (by ring)))

theorem divergence_close {n m : ℕ} (v : Fin n → Fin m → ℝ) (V : ℝ)
    (hV : 0 ≤ V) (hv : ∀ i g, |v i g| ≤ V) (w w' : Fin n → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hw : ∀ i, |w i-w' i| ≤ h) (gamma delta : ℝ) (hg : 0 ≤ gamma) (A : Allocation n m) (i : Fin n) :
    |orderedFlowDivergence (envyFlow v w gamma delta) A i -
      orderedFlowDivergence (envyFlow v w' gamma delta) A i| ≤ 2*n*(2*m*V+2*gamma)*h := by
  have flow (i j : Fin n) :
      |envyFlow v w gamma delta A i j-envyFlow v w' gamma delta A i j| ≤ (2*m*V+2*gamma)*h := by
    unfold envyFlow
    apply (abs_max_sub_max_le_abs _ _ _).trans
    let f := envyResidual v A i j
    change |w i*f+gamma*(w j-w i)-2*delta-(w' i*f+gamma*(w' j-w' i)-2*delta)| ≤ _
    rw [show w i*f+gamma*(w j-w i)-2*delta-(w' i*f+gamma*(w' j-w' i)-2*delta) =
      (w i-w' i)*f+gamma*((w j-w' j)-(w i-w' i)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hg]
    have h1 := mul_le_mul (hw i) (envyResidual_abs_le v V hV hv A i j) (abs_nonneg f) hh
    have h2 := (abs_sub (w j-w' j) (w i-w' i)).trans (add_le_add (hw j) (hw i))
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hg]
  have sumBound (F G : Fin n → ℝ) (hfg : ∀ j, |F j-G j| ≤ (2*m*V+2*gamma)*h) :
      |(∑ j,F j)-∑ j,G j| ≤ (n:ℝ)*((2*m*V+2*gamma)*h) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hfg j))
  unfold orderedFlowDivergence
  rw [show (∑ j, envyFlow v w gamma delta A i j)-(∑ j, envyFlow v w gamma delta A j i)-
      ((∑ j, envyFlow v w' gamma delta A i j)-∑ j, envyFlow v w' gamma delta A j i) =
      ((∑ j, envyFlow v w gamma delta A i j)-∑ j, envyFlow v w' gamma delta A i j)-
      ((∑ j, envyFlow v w gamma delta A j i)-∑ j, envyFlow v w' gamma delta A j i) by ring]
  exact (abs_sub _ _).trans ((add_le_add (sumBound _ _ (flow i)) (sumBound _ _ (fun j => flow j i))).trans (le_of_eq (by ring)))

end FairDivision.FE.MixedManna.Interval
