import SantaClaus.Applications.MinSelect

/-! Turning the first failed integral budget into the two asserted SAT rates. -/
noncomputable section
namespace SantaClaus.MinGroup

def Adequate (d : ℕ) (f : ℕ → ℝ) := ∀ n, 0 ≤ f n ∧
  ((max 1 n : ℕ):ℝ)^d * weight d (max 1 n) ≤ 5 * (f n + 1)^(d+1)

-- uses: crossing height_interval
theorem height_bound {d : ℕ} {f : ℕ → ℝ} (hf : Adequate d f) (B n : ℕ) :
    (height d B (max 1 n) : ℝ) ≤ (48 * stretch B * (5 * cost B * 2^(d+1)) : ℕ) *
      (f n + 1) := by
  let N := max 1 n
  let t := count d B N
  let L := 48*stretch B
  let K := 5*cost B*2^(d+1)
  have hN : 1 ≤ N := le_max_left _ _
  obtain ⟨ht,htn,_,cross⟩ := crossing d B hN
  obtain ⟨hp,hf'⟩ := hf n
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hi : (height d B N:ℝ)*t ≤ L*(N:ℝ) := by
    unfold L
    exact_mod_cast (show height d B N * t ≤ 48 * stretch B * N by
      rw [mul_assoc]
      exact (height_interval d B ht htn rfl).2)
  have lo : (N:ℝ) ≤ (cost B:ℝ)*(2*t)^(d+1)*weight d N := by
    exact_mod_cast cross.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show t+1 ≤ 2*t by change 1 ≤ t at ht; omega) _)))
  have hk : (K:ℝ) ≤ (K:ℝ)^(d+1) := by
    exact_mod_cast Nat.le_self_pow (by omega : d+1 ≠ 0) K
  have key : (N:ℝ)^(d+1) ≤ (K * (f n + 1) * t : ℝ)^(d+1) := by
    calc
      (N:ℝ)^(d+1) = (N:ℝ)^d*N := pow_succ _ _
      _ ≤ (N:ℝ)^d*((cost B:ℝ)*(2*t)^(d+1)*weight d N) :=
        mul_le_mul_of_nonneg_left lo (by positivity)
      _ = ((N:ℝ)^d * weight d N) * ((cost B:ℝ)*2^(d+1)*t^(d+1)) := by
        rw [mul_pow]; ring
      _ ≤ 5*(f n + 1)^(d+1) * ((cost B:ℝ)*2^(d+1)*t^(d+1)) :=
        mul_le_mul_of_nonneg_right hf' (by positivity)
      _ = (K:ℝ) * ((f n + 1)^(d+1) * (t:ℝ)^(d+1)) := by
        unfold K
        push_cast
        ring
      _ ≤ (K:ℝ)^(d+1) * ((f n + 1)^(d+1) * (t:ℝ)^(d+1)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by rw [mul_pow,mul_pow,mul_assoc]
  have hsmall := le_of_pow_le_pow_left₀ (by omega : d+1 ≠ 0) (by positivity) key
  apply le_of_mul_le_mul_right _ ht'
  apply hi.trans
  apply (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg L)).trans
  change (L:ℝ) * (K * (f n + 1) * t) ≤ (↑(L*K):ℝ) * (f n + 1) * t
  simp only [Nat.cast_mul,mul_assoc,le_refl]

theorem scheduleRate : Adequate 3 (fun n => (n:ℝ)^(3/4:ℝ)) := by
  intro n
  have hp : 0 ≤ (n:ℝ)^(3/4:ℝ) := by positivity
  refine ⟨hp,?_⟩
  by_cases h : n = 0
  · subst n
    norm_num [weight,Real.zero_rpow]
  have eq : ((n:ℝ)^(3/4:ℝ))^4 = (n:ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  simp only [max_eq_right (show 1 ≤ n by omega),weight,show ¬ (3:ℕ) = 2 by decide,
    ↓reduceIte,Nat.cast_one,mul_one,show (3:ℕ)+1 = 4 by decide]
  rw [← eq]
  exact (pow_le_pow_left₀ hp (le_add_of_nonneg_right zero_le_one) 4).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

-- uses: roundsLog_bounds
theorem networkRate : Adequate 2 (fun n => (n:ℝ)^(2/3:ℝ) * lg n ^ (1/3:ℝ)) := by
  intro n
  by_cases h : n ≤ 1
  · have eq : lg n = 0 := by interval_cases n <;> simp [lg]
    have hl : roundsLog 1 = 1 := by rw [roundsLog_eq]; decide
    norm_num [eq,weight,max_eq_left h,hl,Real.zero_rpow]
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn' : (0:ℝ) < n := by linarith
  have hl : 1 ≤ lg n := by
    exact (Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn)
  have lg2 : lg (2*n) = 1+lg n := by
    change Real.logb 2 (2*n) = 1+Real.logb 2 n
    rw [Real.logb_mul (by norm_num) hn'.ne',Real.logb_self_eq_one (by norm_num)]
  have hw : (weight 2 n:ℝ) ≤ 5*lg n := by
    have ht := (roundsLog_bounds (show 0 < n by omega)).2.2.1
    rw [lg2] at ht
    simp only [weight,↓reduceIte,Nat.cast_add,Nat.cast_one]
    linarith
  let r := (n:ℝ)^(2/3:ℝ) * lg n ^ (1/3:ℝ)
  have hl' : 0 ≤ lg n := by linarith
  have hp : 0 ≤ r := by unfold r; positivity
  have eq : r^3 = (n:ℝ)^2*lg n := by
    unfold r
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast hl']
    norm_num
  refine ⟨hp,?_⟩
  rw [max_eq_right (show 1 ≤ n by omega)]
  apply (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ (n:ℝ)^2)).trans
  rw [mul_left_comm,← eq]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (le_add_of_nonneg_right zero_le_one) 3) (by norm_num)

end SantaClaus.MinGroup
