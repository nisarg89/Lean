import SantaClaus.Algorithm.Rates

/-! Detection inequalities and conditional means for the tree of exchanges. -/
noncomputable section
namespace SantaClaus

variable {ι : Type*}

/-- The utility potential conditional on reaching a node. -/
def valueMark (G : ℕ) (s : Finset ι) (z : ι → ℝ) : ℝ :=
  2 ^ ((G+15)/16) * ∏ i ∈ s, (1 - G * z i / 2)

/-- Product for one monitored vertex or one free good. -/
def loadMark (s : Finset ι) (d : ι → ℝ) : ℝ :=
  ∏ i ∈ s, (1 + d i / 16)

theorem valueMark_detect (G : ℕ) (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ G * z i ≤ 1) (hl : ∑ i ∈ s, z i ≤ 1/16) :
    1 ≤ valueMark G s z := by
  let c := Real.log 2
  let m := (G + 15) / 16
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ)^m = Real.exp ((m : ℝ) * c) := by
    rw [Real.exp_nat_mul, show Real.exp c = 2 from Real.exp_log (by norm_num)]
  have hf (i : ι) (hi : i ∈ s) :
      Real.exp ((-c * G) * z i) ≤ 1 - G * z i / 2 := by
    obtain ⟨h₀, h₁⟩ := hz i hi
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-c))
      (sub_nonneg.mpr h₁) (show (0 : ℝ) ≤ G * z i by positivity) (by ring)
    simp only [smul_eq_mul, Real.exp_zero, Real.exp_neg,
      show Real.exp c = 2 from Real.exp_log (by norm_num)] at h
    convert h using 1
    · congr 1; ring
    · ring
  have hm : (G : ℝ) ≤ m * 16 := by exact_mod_cast (show G ≤ m * 16 by unfold m; omega)
  have hg : 0 ≤ (m : ℝ) - G * ∑ i ∈ s, z i := by
    linarith [mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ G by positivity)]
  unfold valueMark
  rw [hpow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => by positivity) hf) (by positivity))
  rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
  exact Real.one_le_exp_iff.mpr (by nlinarith [mul_nonneg hc.le hg])

theorem valueMark_bound (G : ℕ) (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, G * z i ≤ 1) (hl : 3/32 ≤ ∑ i ∈ s, z i) :
    valueMark G s z ≤ 2 * Real.exp (-(G : ℝ) / 320) := by
  let m := (G + 15) / 16
  have hpow : (2 : ℝ)^m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hf (i : ι) (hi : i ∈ s) :
      1 - G * z i / 2 ≤ Real.exp (-(G : ℝ) / 2 * z i) := by
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  have hm : (m : ℝ) * 16 ≤ G + 15 := by exact_mod_cast
    (show m * 16 ≤ G + 15 by unfold m; omega)
  have hlog : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  have hlog' : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  unfold valueMark
  rw [hpow]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i hi => by linarith [hz i hi]) hf) (by positivity)) ?_
  rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add,
    show 2 * Real.exp (-(G : ℝ) / 320) = Real.exp (Real.log 2 + -(G : ℝ) / 320)
      by rw [Real.exp_add, Real.exp_log (by norm_num)]]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hm hlog',
    mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ G by positivity),
    mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ G by positivity)]

theorem loadMark_lower (s : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ 2) :
    (2 : ℝ) ^ ((∑ i ∈ s, d i) / 16) ≤ loadMark s d := by
  unfold loadMark
  rw [Real.rpow_def_of_pos (by norm_num), Finset.sum_div, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
  obtain ⟨h₀, h₁⟩ := hd i hi
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (Real.log 2))
    (show 0 ≤ 1 - d i / 16 by linarith) (show 0 ≤ d i / 16 by positivity) (by ring)
  simp only [smul_eq_mul, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  convert h using 1
  · congr 1; ring
  · ring

theorem branch_product_bound (s : Finset ι) (c : ι → ℝ) {d U : ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (_hd : 0 ≤ d) (hU : d + ∑ i ∈ s, c i ≤ U) :
    (1 + d/16) * (∏ i ∈ s, (1 + c i/32)) ≤ Real.exp (U/16) := by
  have hf (i : ι) (hi : i ∈ s) : 1 + c i / 32 ≤ Real.exp (c i / 32) := by
    simpa only [add_comm] using Real.add_one_le_exp (c i / 32)
  have hd' : 1 + d/16 ≤ Real.exp (d/16) := by
    simpa only [add_comm] using Real.add_one_le_exp (d/16)
  have h₀ (i : ι) (hi : i ∈ s) : 0 ≤ 1 + c i / 32 := by linarith [hc i hi]
  refine le_trans (mul_le_mul hd' (Finset.prod_le_prod₀ h₀ hf)
    (Finset.prod_nonneg h₀) (by positivity)) ?_
  rw [← Real.exp_sum, ← Finset.sum_div, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [Finset.sum_nonneg hc])

theorem branch_exp_bound {U : ℝ} (h₀ : 0 ≤ U) (h₁ : U ≤ 3) :
    Real.exp (U/16) ≤ 1 + U/8 := by
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
  apply (div_le_iff₀ (by linarith : 0 < 1 - U/16)).2
  nlinarith

end SantaClaus
