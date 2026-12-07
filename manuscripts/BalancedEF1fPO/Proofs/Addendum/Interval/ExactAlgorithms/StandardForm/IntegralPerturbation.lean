import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.PerturbedWitness
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.Precision
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.KroneckerPerturbation
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.RealArgmaxFewTies

/-! Explicit generic rational values with few choices and one exact interval solution on a supported face. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.IntegralPerturbation
open Optimization

def radius (n m V : ℕ) : ℚ := deltaRat n m (V+1)/(8*(m+1:ℕ))

def values {n m : ℕ} (v : Fin n → Fin m → ℤ) (V : ℕ) := KroneckerPerturbation.values v
  (KroneckerPerturbation.denominator n V (radius n m V))

theorem radius_fits {n : ℕ} (hn : 0 < n) (m V : ℕ) :
    0 < radius n m V ∧ (radius n m V:ℝ) ≤ 1 ∧ (1/4:ℝ)+2*m*(radius n m V:ℝ)<1 ∧
      2*m*(radius n m V:ℝ) < supportFloor n m ((V:ℝ)+1) (1/4) / (paretoDen n m V:ℕ) := by
  obtain ⟨hd,hd1,_,hg⟩ := exact_precision hn m (V+1)
  let e : ℝ := deltaRat n m (V+1)
  let s : ℝ := radius n m V
  change 0 < e at hd
  have he : e ≤ 1 := hd1.trans (min_le_left _ _)
  have es : s = e/(8*((m:ℝ)+1)) := by simp [s,e,radius]
  have hs : 0 < s := by rw [es]; positivity
  have eprod : s*(8*((m:ℝ)+1))=e := by rw [es]; field_simp
  have hm0 : (0:ℝ) ≤ m := by positivity
  have tiny : (2:ℝ)*m*s ≤ e/4 := by nlinarith only [eprod,hs]
  have sb : s ≤ 1 := by nlinarith only [eprod,he,mul_nonneg hm0 hs.le]
  have hD : paretoDen n m V ≤ paretoDen n m (V+1) := by unfold paretoDen; gcongr <;> omega
  have hD0 : (0:ℝ)<paretoDen n m V := by dsimp [paretoDen]; positivity
  have hr : 0 ≤ supportFloor n m ((V:ℝ)+1) (1/4) := by dsimp [supportFloor]; positivity
  push_cast at hg
  refine ⟨by change 0 < (radius n m V:ℝ) at hs; exact_mod_cast hs,sb,by linarith only [tiny,he],?_⟩
  exact (tiny.trans_lt hg).trans_le (div_le_div_of_nonneg_left hr hD0 (by exact_mod_cast hD))

theorem witness {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (lo hi : ℤ) (ha : Admissible n m lo hi)
    (v : Fin n → Fin m → ℤ) (V : ℕ) (hv : ∀ i g, (v i g).natAbs ≤ V) :
    (∃ (A : Allocation n m) (w : Fin n → ℝ), Supported lo hi (toReal (values v V)) (integralFractional A) w ∧
       IntegralSolution lo hi (fun i g => (v i g:ℝ)) A) ∧
      ∀ w ξ : Fin n → ℝ, (∀ i, 0 < w i) → (supportedAssignments (realMaximizingAgents (values v V) w ξ)).card ≤ 2^(2*n-2) := by
  let anchor : Fin n := ⟨0,hn⟩
  obtain ⟨hp,h1,hf,he⟩ := radius_fits hn m V
  obtain ⟨gen,close⟩ := KroneckerPerturbation.nearby hm v hv anchor (radius n m V) hp
  have hc (i g) : |toReal (values v V) i g-(v i g:ℝ)| ≤ (radius n m V:ℝ) := by
    obtain ⟨hl,hh⟩ := close i g
    change |((values v V i g:ℚ):ℝ)-(v i g:ℝ)| ≤ _
    have h : |values v V i g-(v i g:ℚ)| ≤ radius n m V := (abs_of_pos hl).le.trans hh.le
    exact_mod_cast h
  obtain ⟨A,w,_,_,hs,ha'⟩ := perturbed_support_original hn lo hi ha v V hv (toReal (values v V))
    (radius n m V) (by exact_mod_cast hp.le) h1 hc hf he
  exact ⟨⟨A,w,hs,ha'⟩,fun w ξ hw => real_argmax_supported_assignments_card_le anchor _ gen w ξ hw⟩

end FairDivision.FE.MixedManna.Interval.IntegralPerturbation
