import Algorithms.SC.Search
import Algorithms.SC.FP

/-! Iterate a total polynomial-time test until it returns a nonempty output. -/
noncomputable section
namespace SantaClaus
open Complexity

theorem searchPolynomial {f : Word → Word} (hf : f ∈ FP) :
    ∃ (M : Machine) (D r : ℕ), ∀ (x y : Word) (n : ℕ), 2 ≤ n → y ≠ [] →
      (∀ j : ℕ, f (searchInput x j) = [] ∨ f (searchInput x j) = y) →
      f (searchInput x n) = y →
      Runs M x y (D * ((x.length:ℝ) + n + 1)^r) := by
  classical
  obtain ⟨M,C,d,run⟩ := runs_of_fp hf
  refine ⟨sequentialSearch M,10+2*C*2^d,d+2,?_⟩
  intro x y n hn hy hvalid hlast
  have he : ∃ j, 2 ≤ j ∧ f (searchInput x j) = y := ⟨n,hn,hlast⟩
  let j := Nat.find he
  have hj : j ≤ n := Nat.find_min' he ⟨hn,hlast⟩
  have hj' : 2 ≤ j ∧ f (searchInput x j) = y := Nat.find_spec he
  let R := (x.length:ℝ) + n + 1
  have hx : (0:ℝ) ≤ x.length := Nat.cast_nonneg _
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hr : 1 ≤ R := by unfold R; linarith
  let T := (C:ℝ)*(2*R)^d
  have ht (k : ℕ) (hk : k ≤ j) : Runs M (searchInput x k) (f (searchInput x k)) T := by
    apply (run _).mono
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    simp only [searchInput,List.length_append,List.length_replicate,List.length_cons]
    push_cast
    unfold R
    linarith [show (k:ℝ) ≤ n by exact_mod_cast hk.trans hj]
  have hb : ∀ k : ℕ, 2 ≤ k → k < j → Runs M (searchInput x k) [] T := by
    intro k hk hkj
    have hh := (hvalid k).resolve_right fun hy => Nat.find_min he hkj ⟨hk,hy⟩
    rw [←hh]
    exact ht k hkj.le
  have ha := ht j le_rfl
  rw [hj'.2] at ha
  apply (sequentialSearch_runs hj'.1 hy hb ha).mono
  have hjr : (x.length:ℝ)+j+1 ≤ R := by
    unfold R
    gcongr
  have hjR : (j:ℝ) ≤ R := by linarith
  have hd : R ≤ R^(d+1) := le_self_pow₀ hr (Nat.succ_ne_zero _)
  have hD : 1 ≤ R^(d+2) := one_le_pow₀ hr
  have hc : T ≤ (C:ℝ)*2^d*R^(d+1) := by
    rw [show T = (C:ℝ)*(2*R)^d from rfl,mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.le_succ d)) (by positivity)
  have hh : 3*((x.length:ℝ)+j+1)+2*T+4 ≤ (7+2*(C:ℝ)*2^d)*R^(d+1) := by linarith
  have hm := mul_le_mul hjR hh (by unfold T; positivity) (by positivity)
  unfold searchTime
  push_cast
  rw [pow_succ R (d+1)] at hD ⊢
  linarith

end SantaClaus
