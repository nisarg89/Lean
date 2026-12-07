import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Rational.FiniteExactness
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScaling

/-! An exact original integer witness on a perturbed welfare face of the common-interval polytope. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open Optimization

theorem deletion_perturb {n m : ℕ} (u v : Fin n → Fin m → ℝ) (sigma gamma : ℝ)
    (hs : 0 ≤ sigma) (hc : ∀ i g, |u i g-v i g| ≤ sigma) (A : Allocation n m)
    (h : ApproxDeletions u A gamma) : ApproxDeletions v A (gamma+2*m*sigma) := by
  have close (i : Fin n) (X : Finset (Fin m)) :
      |additiveValue u i X-additiveValue v i X| ≤ (m:ℝ)*sigma := by
    unfold additiveValue
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ g ∈ X, |u i g-v i g| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ X, sigma := Finset.sum_le_sum (fun g _ => hc i g)
      _ = X.card * sigma := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa using X.card_le_univ : X.card ≤ m)) hs
  intro i j
  obtain ⟨C,G,hC,hG,hcomp⟩ := h i j
  exact ⟨C,G,hC,hG,by linarith only [hcomp,(abs_le.mp (close i (bundle A j \ G))).1,(abs_le.mp (close i (bundle A i \ C))).2]⟩


theorem perturbed_support_original {n m : ℕ} (hn : 0<n) (lo hi : ℤ) (ha : Admissible n m lo hi)
    (v : Fin n → Fin m → ℤ) (V : ℕ) (hv : ∀ i g, (v i g).natAbs ≤ V)
    (u : Fin n → Fin m → ℝ) (sigma : ℝ) (hs : 0 ≤ sigma) (hs1 : sigma ≤ 1)
    (hc : ∀ i g, |u i g-(v i g:ℝ)| ≤ sigma) (hf : 1/4+2*m*sigma < 1)
    (he : 2*m*sigma < supportFloor n m ((V:ℝ)+1) (1/4) / ((Nat.factorial (n+1)*(m*V+1)^(n+1):ℕ):ℝ)) :
    ∃ (A : Allocation n m) (w : Fin n → ℝ), (∑ i,w i)=1 ∧ (∀ i, supportFloor n m ((V:ℝ)+1) (1/4) ≤ w i) ∧
      Supported lo hi u (integralFractional A) w ∧ IntegralSolution lo hi (fun i g => (v i g:ℝ)) A := by
  let vR := fun i g => (v i g:ℝ)
  let rho := supportFloor n m ((V:ℝ)+1) (1/4)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < rho := by dsimp [rho,supportFloor]; positivity
  have hu (i g) : |u i g| ≤ (V:ℝ)+1 := by
    have hval : |(v i g:ℝ)| ≤ V := by
      exact_mod_cast (by simpa using (Int.ofNat_le.mpr (hv i g)) : |v i g| ≤ (V:ℤ))
    have ht := abs_add_le (u i g-(v i g:ℝ)) (v i g:ℝ)
    rw [sub_add_cancel] at ht
    linarith only [ht,hval,hc i g,hs1]
  obtain ⟨A,w,hA,hw1,hfloor,hsup,hdel⟩ := positive_weight_approximation hn lo hi ha u
    ((V:ℝ)+1) (1/4) (by linarith only [(show (0:ℝ) ≤ V by positivity)]) hu (by norm_num)
  refine ⟨A,w,hw1,hfloor,hsup,hA,exact_deletions_integer v A _ hf
    (deletion_perturb u vR sigma (1/4) hs hc A hdel),?_⟩
  apply exact_pareto_integer hn lo hi ha v V hv A hA w rho (2*m*sigma) hr hfloor he
  intro y hy
  have hAa := (integralFractional_feasible_iff _ _ _).2 hA
  have hn0 (i : Fin n) := (hsup.1 i).le
  have h1 := weightedWelfare_perturb_abs_le vR u w y sigma hs hc hn0
    (normalizedWeight_le_one w hn0 hw1) hy.1 hy.2.1
  have h2 := weightedWelfare_perturb_abs_le vR u w (integralFractional A) sigma hs hc hn0
    (normalizedWeight_le_one w hn0 hw1) hAa.1 hAa.2.1
  change weightedWelfare vR w y ≤ weightedWelfare vR w (integralFractional A) + _
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).2,hsup.2 y hy]

theorem cleared_integralSolution_iff {n m : ℕ} (lo hi : ℤ) (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) :
    IntegralSolution lo hi (fun i g => (rationalTableNum v i g:ℝ)) A ↔
      IntegralSolution lo hi (toReal v) A := by
  have hd : (0:ℝ) < rationalTableDen v := by exact_mod_cast rationalTableDen_pos v
  have hp (x : Fin n → Fin m → ℝ) :
      ParetoOptimal lo hi (fun i g => (rationalTableNum v i g:ℝ)) x ↔ ParetoOptimal lo hi (toReal v) x := by
    unfold ParetoOptimal
    simp only [rationalTableNum_fractionalValue,mul_le_mul_iff_right₀ hd,mul_lt_mul_iff_right₀ hd]
    rfl
  exact and_congr_right (fun _ => and_congr (rationalTableNum_ef11_iff v A) (hp _))


end FairDivision.FE.MixedManna.Interval
