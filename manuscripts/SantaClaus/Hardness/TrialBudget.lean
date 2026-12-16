import SantaClaus.Algorithm.Rates
import Algorithms.SC.Sources
import Algorithms.SC.Frame

/-! Common integral parameters for all accuracy trials. -/
noncomputable section
namespace SantaClaus.Trial
open Complexity

def accuracy (C a t : ℕ) := 2*C*C*t^a

def reserve (C a t e : ℕ) := 2*C*t^a*(e+1)

def budget (C₀ C a k V t e : ℕ) :=
  C₀ * ((k/t+1) * roundsLog V + t^a) + reserve C a t e

variable {C₀ C a k V t e H n A : ℕ}

theorem budget_fp (C₀ C a : ℕ) {k V t e : Word → ℕ}
    (hk : UnaryFn k) (hV : UnaryFn V) (ht : UnaryFn t) (he : UnaryFn e) :
    UnaryFn (fun w => budget C₀ C a (k w) (V w) (t w) (e w)) := by
  have hL : UnaryFn (fun w => roundsLog (V w)) := by
    simp_rw [roundsLog_eq]
    exact (UnaryFn.const 2).clog ((UnaryFn.const 2).mul hV)
  exact ((UnaryFn.const C₀).mul ((((hk.div ht).add (UnaryFn.const 1)).mul hL).add
    (ht.pow_const a))).add (((UnaryFn.const (2*C)).mul
      (ht.pow_const a)).mul (he.add (UnaryFn.const 1)))

theorem budget_bounds (hV : 1 ≤ V) (ht : 1 ≤ t) (hk : t ≤ k) :
    (C₀:ℝ) * max ((k:ℝ) * lg (2 * V) / t) ((t:ℝ)^a) ≤ budget C₀ C a k V t e ∧
    reserve C a t e ≤ budget C₀ C a k V t e ∧
    (budget C₀ C a k V t e : ℝ) ≤
      4*C₀*((k:ℝ) / t)*lg (2*V) + C₀*(t:ℝ)^a + reserve C a t e := by
  obtain ⟨hl,h₁,h₂,_,_⟩ := roundsLog_bounds hV
  have ht' : (0:ℝ) < t := by positivity
  have lo : (k:ℝ) / t ≤ (↑(k/t : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ ht']
    have h : k ≤ (k/t+1)*t := by
      rw [add_mul,one_mul,Nat.mul_comm (k/t)]
      exact (Nat.div_add_mod k t).symm.le.trans (Nat.add_le_add_left (Nat.mod_lt k ht).le _)
    exact_mod_cast h
  have hi : (↑(k/t : ℕ) : ℝ) + 1 ≤ 2*((k:ℝ)/t) := by
    rw [←mul_div_assoc,le_div_iff₀ ht']
    have h : (k/t+1)*t ≤ 2*k := by
      rw [add_mul,one_mul,two_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self k t) hk
    exact_mod_cast h
  have hz : 0 ≤ lg (2*V) := zero_le_one.trans hl
  unfold budget
  refine ⟨?_,Nat.le_add_left _ _,?_⟩
  · push_cast
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply max_le _ (le_add_of_nonneg_left (by positivity))
    rw [mul_div_right_comm]
    exact (mul_le_mul lo h₁ hz (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · push_cast
    rw [mul_add]
    apply add_le_add_left
    apply add_le_add_left
    have hh := mul_le_mul hi h₂ (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg C₀ : (0:ℝ) ≤ C₀)).trans_eq (by ring)

theorem accuracy_pos (hC : 0 < C) (ht : 0 < t) : 0 < accuracy C a t := by
  unfold accuracy
  positivity

theorem margin (hC : 0 < C) (ht : 1 ≤ t) (hn : 1 ≤ n) (hA : 1 ≤ A)
    (hr : reserve C a t e ≤ H) (hl : (H : ℝ) ≤ C * lg n)
    (hu : lg n ≤ (C : ℝ) * H) (hg : (H : ℝ) ≤ C * lg A * (t : ℝ)^a) :
    e ≤ n ∧ 2 * ((2:ℝ)^e * (n:ℝ)^(1 / (accuracy C a t : ℝ))) ≤ A := by
  have hC' : (0:ℝ) < C := by positivity
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ : (0:ℝ) < t := zero_lt_one.trans_le ht'
  have hn' : (0:ℝ) < n := by positivity
  have hA' : (0:ℝ) < A := by positivity
  have hbase : (0:ℝ) < C * (t:ℝ)^a := by positivity
  have hr' : 2*(C:ℝ)*(t:ℝ)^a*(e+1) ≤ H := by exact_mod_cast (show 2*C*t^a*(e+1) ≤ H from hr)
  have hpay : (e:ℝ)+1 ≤ lg A / 2 := by
    apply le_of_mul_le_mul_left _ hbase
    linarith
  have hnlog : (e:ℝ) ≤ lg n := by
    have h₀ : (C:ℝ) * e ≤ 2*(C:ℝ)*(t:ℝ)^a*(e+1) := by
      have h₁ : (C:ℝ) ≤ 2*C*(t:ℝ)^a := by
        exact le_trans (by linarith : (C:ℝ) ≤ 2*C)
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht'))
      exact mul_le_mul h₁ (by linarith) (by positivity) (by positivity)
    exact le_of_mul_le_mul_left (h₀.trans (hr'.trans hl)) hC'
  have hprice : lg n * (1 / (accuracy C a t : ℝ)) ≤ lg A / 2 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by exact_mod_cast accuracy_pos (a := a) hC ht :
      (0:ℝ) < accuracy C a t)]
    unfold accuracy
    push_cast
    exact hu.trans ((mul_le_mul_of_nonneg_left hg hC'.le).trans_eq (by ring))
  have logeq (u : ℝ) (hu : 0 < u) : (2:ℝ) ^ lg u = u :=
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hu
  constructor
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hnlog
    rw [Real.rpow_natCast,logeq _ hn'] at h
    exact (Nat.lt_two_pow_self : e < 2^e).le.trans (by exact_mod_cast h)
  · calc
      _ = (2:ℝ)^(1 + ((e:ℝ) + lg n * (1 / (accuracy C a t : ℝ)))) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one,
          Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast,
          Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),logeq _ hn']
      _ ≤ (2:ℝ) ^ lg A := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := logeq _ hA'

end SantaClaus.Trial
