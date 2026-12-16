import Algorithms.SC.Scale
import Algorithms.SC.Sources

/-! Polynomial overhead on a fixed exponential SAT time scale. -/
noncomputable section
namespace SantaClaus.Trial
open scoped Classical

def rate (a : ℝ) (n : ℕ) := ((max 1 n : ℕ):ℝ)^a

def satScale (a : ℝ) : Scale SATInput :=
  ⟨fun s => (2:ℝ)^rate a (satSize s),
    fun _ => Real.one_le_rpow (by norm_num) (by unfold rate; positivity)⟩

theorem sat_scale_exp {a C : ℝ} {g : SATInput → ℝ}
    (h : ∀ s, g s ≤ (2:ℝ)^(C * rate a (satSize s))) : (satScale a).Small g := by
  obtain ⟨D,hD⟩ := exists_nat_ge C
  refine ⟨1,D,fun s => ?_⟩
  apply (h s).trans
  change _ ≤ ((1:ℕ):ℝ) * ((2:ℝ)^rate a (satSize s))^D
  rw [Nat.cast_one,one_mul,←Real.rpow_mul_natCast (by norm_num),mul_comm C]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hD (by unfold rate; positivity))

theorem sat_scale_size {a : ℝ} (ha : 1/2 ≤ a) :
    (satScale a).Small (fun s => satSize s) := by
  have ha' : 0 < a := by linarith
  apply sat_scale_exp (C := 4)
  intro s
  let n := max 1 (satSize s)
  have hn : (0:ℝ) < n := by exact_mod_cast (le_max_left 1 (satSize s))
  have hl : Real.log n ≤ 2*(n:ℝ)^a := by
    apply (Real.log_natCast_le_rpow_div n ha').trans
    rw [div_le_iff₀ ha']
    nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (n:ℝ)^a by positivity)]
  have hb : lg n ≤ 4*(n:ℝ)^a := by
    rw [lg,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    have h₂ : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (n:ℝ)^a by positivity)]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb
  rw [show (2:ℝ)^lg n = n from Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) hn] at h
  exact (Nat.cast_le.mpr (le_max_right _ _)).trans h

theorem sat_scale_result {a : ℝ}
    (h : (satScale a).Call satBits (fun s => [decide (satYes s)])) :
    SATExp (fun n => (n:ℝ)^a) := by
  obtain ⟨M,C,d,run⟩ := h.time
  refine ⟨M,C*2^d,d,fun s => ⟨_,(run s).mono ?_,decide_eq_true_iff⟩⟩
  have hq : rate a (satSize s) ≤ 1 + (satSize s:ℝ)^a := by
    unfold rate
    cases le_total 1 (satSize s) with
    | inl hp => rw [max_eq_right hp]; linarith
    | inr hp => rw [max_eq_left hp,Nat.cast_one,Real.one_rpow]; exact le_add_of_nonneg_right (by positivity)
  have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hq
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one] at ht
  simp only [satScale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) (by positivity)

end SantaClaus.Trial
