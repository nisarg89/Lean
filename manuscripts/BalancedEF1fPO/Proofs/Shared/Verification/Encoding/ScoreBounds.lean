import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Interlacing
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.Regularization

/-! Quantitative score, welfare and slack comparisons at one weight. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open FairDivision.Optimization

def bonusBound (n H : ℕ) (K : ℝ) : ℝ := 1+2*n*H^2*K

theorem bounds_prefixPotential {n m : ℕ} (H : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (p : Fin m → ℝ) (hp : ∀ g, |p g| ≤ K) (A : Allocation n m) :
    0 ≤ prefixPotential H p A ∧ prefixPotential H p A ≤ bonusBound n H K := by
  constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ =>
      add_nonneg (prefixBest_nonneg _ _ _) (prefixBest_nonneg _ _ _)
  · have hbound (i : Fin n) (r : ℕ) (hr : r ∈ Finset.range H) :
        prefixBest p (bundle A i) (r+1) + prefixBest (fun g => -p g) (bundle A i) (r+1) ≤
          2*(H:ℝ)*K := by
      have hp1 := prefixBest_le p (bundle A i) (r+1) K hK (fun g => (abs_le.mp (hp g)).2)
      have hn1 := prefixBest_le (fun g => -p g) (bundle A i) (r+1) K hK
        (fun g => by linarith only [(abs_le.mp (hp g)).1])
      have hrn : r+1 ≤ H := Finset.mem_range.mp hr
      have hmul := mul_le_mul_of_nonneg_right (show ((r+1 : ℕ):ℝ) ≤ H by exact_mod_cast hrn) hK
      linarith only [hp1,hn1,hmul]
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
      Finset.sum_le_sum (s := Finset.range H) (hbound i)
    simp only [Finset.sum_const,Finset.card_univ, Finset.card_range,Fintype.card_fin,nsmul_eq_mul] at hs
    unfold prefixPotential bonusBound
    linarith only [hs]

theorem continuous_score {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ} (H : ℕ)
    (v : Fin n → Fin m → ℝ) (w : Θ → Fin n → ℝ) (p : Θ → Fin m → ℝ) (eta : ℝ)
    (hw : Continuous w) (hp : Continuous p) (A : Allocation n m) :
    Continuous (fun t => score H v (w t) (p t) eta A) := by
  have hm (k : ℕ) (i : Fin n) : Continuous (fun t => prefixBest (p t) (bundle A i) k) :=
    (prefixBest_continuous _ _).comp hp
  have hpneg : Continuous (fun t => fun g => -p t g) := hp.neg
  have hm' (k : ℕ) (i : Fin n) : Continuous (fun t => prefixBest (fun g => -p t g) (bundle A i) k) :=
    (prefixBest_continuous _ _).comp hpneg
  unfold score weightedWelfare prefixPotential
  apply Continuous.add
  · exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hw).mul continuous_const
  · apply continuous_const.mul
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun r _ => (hm _ _).add (hm' _ _)

theorem exists_score_maximum {n m : ℕ} (hn : 0 < n) (L H : ℕ) (ha : Admissible n m L H)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) (p : Fin m → ℝ) (eta : ℝ) :
    ∃ A, IntegralFeasible L H A ∧ ∀ C, IntegralFeasible L H C →
      score H v w p eta C ≤ score H v w p eta A := by
  classical
  let S := Finset.univ.filter (IntegralFeasible (n := n) (m := m) L H)
  obtain ⟨C,hC⟩ := exists_integralFeasible hn L H ha
  have hS : S.Nonempty := ⟨C,by simpa [S] using hC⟩
  obtain ⟨A,hA,hm⟩ := Finset.exists_max_image S (score H v w p eta) hS
  exact ⟨A,by simpa [S] using hA,fun C hC => hm C (by simpa [S] using hC)⟩

theorem near_score_bounds {n m : ℕ} (hn : 0 < n) (L H : ℕ) (hH : 0 < H)
    (ha : Admissible n m L H) (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ)
    (V : ℝ) (hV : 0 ≤ V) (hv : ∀ i g, |w i * v i g| ≤ V)
    (lam eta kappa : ℝ) (hlam : 0 ≤ lam) (heta : 0 ≤ eta) (z : DualPoint n m)
    (hz : z ∈ dualFeasibleBox v w (dualBoxRadiusAt V))
    (hmin : ∀ y ∈ dualFeasibleBox v w (dualBoxRadiusAt V), regularized L H lam z ≤ regularized L H lam y)
    (A : Allocation n m) (hA : IntegralFeasible L H A)
    (hnear : ∀ C, IntegralFeasible L H C → score H v w z.2 eta C ≤ score H v w z.2 eta A+kappa) :
    (∀ x, FractionalFeasible L H x → weightedWelfare v w x ≤ weightedWelfare v w (integralFractional A) +
      eta*bonusBound n H (dualBoxRadiusAt V)+kappa) ∧
    ∀ i, (∑ g ∈ bundle A i, edgeSlack v w z.1 z.2 i g) + rowPenalty L H (bundle A i).card (z.1 i) ≤
      lam*((n+m : ℕ):ℝ)*(dualBoxRadiusAt V)^2 + eta*bonusBound n H (dualBoxRadiusAt V)+kappa := by
  obtain ⟨B,hB,hbest,hdual⟩ := regularized_welfare_gap hn (L:ℤ) (H:ℤ) (by positivity)
    (by exact_mod_cast hH) ha v w V hV hv lam hlam z hmin
  have hR : 0 ≤ dualBoxRadiusAt V := by unfold dualBoxRadiusAt; linarith
  have hbonus (X : Allocation n m) := bounds_prefixPotential H _ hR z.2 hz.2.1 X
  have hn := hnear B hB
  unfold score at hn
  have hgap : weightedWelfare v w (integralFractional B) ≤ weightedWelfare v w (integralFractional A) +
      eta*bonusBound n H (dualBoxRadiusAt V)+kappa := by
    linarith only [hn, mul_nonneg heta (hbonus B).1,mul_le_mul_of_nonneg_left (hbonus A).2 heta]
  refine ⟨fun x hx => (hbest x (by simpa using hx)).trans hgap, ?_⟩
  intro i
  have hnn (j : Fin n) : 0 ≤ (∑ g ∈ bundle A j, edgeSlack v w z.1 z.2 j g) +
      rowPenalty L H (bundle A j).card (z.1 j) := by
    refine add_nonneg (Finset.sum_nonneg fun g _ => edgeSlack_nonneg _ _ _ _ hz.2.2 _ _) ?_
    exact rowPenalty_nonnegative (by exact_mod_cast (hA j).1) (by exact_mod_cast (hA j).2) _
  have hx := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  rw [← integral_dual_gap] at hx
  push_cast at hdual ⊢
  linarith only [hx,hdual,hgap]
end FairDivision.FE.MixedManna.Interval
