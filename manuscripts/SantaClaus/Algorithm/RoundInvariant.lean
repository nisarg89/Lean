import SantaClaus.Algorithm.Parameters

/-! Utility losses and coverage in the two kinds of rounds in Algorithm 1. -/
noncomputable section
namespace SantaClaus

def roundFloor (n h t : ℕ) : ℚ :=
  1 / (128 * (congestionSC n h : ℚ) * t) - (t : ℚ) / lossSC n h

theorem roundFloor_gt {n h t : ℕ} (ht : 0 < t) (he : t ≤ 4 * roundsLog n) :
    1 / (lossSC n h : ℚ) < roundFloor n h t := by
  have hk : 0 < (congestionSC n h : ℚ) := by exact_mod_cast congestion_pos n h
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hG : 2^16 * (congestionSC n h : ℚ) * t^2 ≤ lossSC n h := by
    exact_mod_cast loss_reserve n h t he
  have hG' : (0 : ℚ) < lossSC n h := lt_of_lt_of_le (by positivity) hG
  have hl : (t : ℚ) + 1 ≤ 2 * t := by linarith
  have hm := mul_le_mul_of_nonneg_right hl (show (0 : ℚ) ≤ 128 * congestionSC n h * t by positivity)
  unfold roundFloor
  field_simp
  nlinarith [show (0 : ℚ) < congestionSC n h * (t : ℚ)^2 by positivity]

theorem roundFloor_new {n h t : ℕ} (ht : 0 < t) {u : ℚ}
    (hu : 1 / (128 * (congestionSC n h : ℚ) * t) ≤ u) :
    roundFloor n h t ≤ u - 1 / (lossSC n h : ℚ) := by
  refine sub_le_sub hu (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast ht

theorem roundFloor_old {n h t : ℕ} (ht : 0 < t) {u : ℚ}
    (hu : roundFloor n h t ≤ u) :
    roundFloor n h (t+1) ≤ t / ((t : ℚ) + 1) * u - 1 / (lossSC n h : ℚ) := by
  have hk : 0 < (congestionSC n h : ℚ) := by exact_mod_cast congestion_pos n h
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hu (show (0 : ℚ) ≤ t / ((t : ℚ) + 1) by positivity)) le_rfl)
  unfold roundFloor
  rw [Nat.cast_succ, mul_sub, ← sub_add_eq_sub_sub]
  rw [show (t : ℚ) / (t + 1) * (1 / (128 * congestionSC n h * t : ℚ)) =
    1 / (128 * congestionSC n h * (t + 1) : ℚ) by field_simp]
  rw [← mul_div_assoc, ← add_div]
  refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (by positivity)) _
  gcongr
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))

theorem roundFloor_augment {n h t : ℕ} (ht : 0 < t) {u : ℚ}
    (hu : roundFloor n h t ≤ u) :
    roundFloor n h (t+1) ≤ u - 1 / (lossSC n h : ℚ) := by
  have hk : 0 < (congestionSC n h : ℚ) := by exact_mod_cast congestion_pos n h
  refine le_trans ?_ (sub_le_sub hu le_rfl)
  unfold roundFloor
  rw [Nat.cast_succ, ← sub_add_eq_sub_sub, ← add_div]
  exact sub_le_sub (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) le_rfl

theorem progress_augment {r r' released : ℕ}
    (h₁ : 2 * released ≤ (r + 1) / 2)
    (h₂ : r' + (r + 1) / 2 ≤ r + released) :
    4 * r' ≤ 3 * r := by
  omega

theorem progress_exchange {r r' switched matched : ℕ}
    (h₁ : (r + 1) / 2 ≤ switched + 2 * matched)
    (h₂ : r' + switched + matched ≤ r) :
    4 * r' ≤ 3 * r := by
  omega

theorem rounds_complete {n : ℕ} (r : ℕ → ℕ) (hstart : r 0 ≤ n)
    (hstep : ∀ t < 4 * roundsLog n, 4 * r (t+1) ≤ 3 * r t) :
    r (4 * roundsLog n) = 0 := by
  have cut (k : ℕ) (hk : k ≤ roundsLog n) : 2^k * r (4*k) ≤ n := by
    induction k with
    | zero => simpa using hstart
    | succ k ih =>
      have h₀ := hstep (4*k) (by omega)
      have h₁ := hstep (4*k+1) (by omega)
      have h₂ := hstep (4*k+2) (by omega)
      have h₃ := hstep (4*k+3) (by omega)
      rw [show 4*k+1+1 = 4*k+2 by omega] at h₁
      rw [show 4*k+2+1 = 4*k+3 by omega] at h₂
      rw [show 4*k+3+1 = 4*(k+1) by omega] at h₃
      have half : 2 * r (4*(k+1)) ≤ r (4*k) := by omega
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ half).trans (ih (by omega))
  have h := cut (roundsLog n) le_rfl
  have hl : 2 * n ≤ 2 ^ roundsLog n := by
    rw [roundsLog_eq]
    exact Nat.le_pow_clog (by decide) _
  by_contra! hz
  have hn : 2^roundsLog n ≤ n := by
    simpa only [mul_one] using (Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr hz)).trans h
  have : 0 < 2^roundsLog n := by positivity
  omega

end SantaClaus
