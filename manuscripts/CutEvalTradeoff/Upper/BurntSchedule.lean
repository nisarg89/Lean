import CutEvalTradeoff.Upper.BurntBudget

/-! Amortized shares and query budgets along decreasing phase levels. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper.BurntBudget

def dyadic (q : ℕ) : ℝ := 1 / (2 : ℝ) ^ q

def baseSize (B : ℕ) : ℕ := 16 ^ (B + 1)

def clippedLevel (B k : ℕ) : ℕ := max B (exponent k)

def scheduledAllowance (B : ℕ) (goal : ℝ) (k : ℕ) : ℝ :=
  goal * Real.exp (64 * (dyadic (clippedLevel B k) - dyadic B))

def scheduledCuts (B k : ℕ) : ℝ :=
  (baseSize B : ℝ) + 512 * (1 - dyadic (clippedLevel B k))

def keptCuts (B k : ℕ) : ℝ :=
  (baseSize B : ℝ) + 512 * (1 - 2 * dyadic (exponent k))

def evalMultiplier (B : ℕ) : ℕ := max 2560 (2 * baseSize B)

def scheduledEvals (B k : ℕ) : ℝ :=
  (evalMultiplier B : ℝ) * ((exponent k : ℝ) + 1)

def keptEvals (B k : ℕ) : ℝ :=
  (evalMultiplier B : ℝ) * ((3 * exponent k / 4 : ℕ) + 1)

private theorem dyadic_pos (q : ℕ) : 0 < dyadic q := by unfold dyadic; positivity

private theorem dyadic_anti {q p : ℕ} (h : q ≤ p) : dyadic p ≤ dyadic q := by
  unfold dyadic
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)

private theorem dyadic_prev {q : ℕ} (h : 0 < q) : dyadic (q - 1) = 2 * dyadic q := by
  have he : q - 1 + 1 = q := by omega
  unfold dyadic
  conv_rhs => rw [← he, pow_succ]
  field_simp

private theorem exp_half_error (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    Real.exp (ε / 2) ≤ 1 + ε := by
  have hp : 0 < 1 - ε / 2 := by linarith only [hε']
  have hE : 1 - ε / 2 ≤ 1 / Real.exp (ε / 2) := by
    have he := Real.add_one_le_exp (-(ε / 2))
    rw [Real.exp_neg] at he
    rw [one_div]
    linarith only [he]
  have hl := (le_div_iff₀ (Real.exp_pos (ε / 2))).mp hE
  have hh : 1 ≤ (1 + ε) * (1 - ε / 2) := by
    have h := mul_nonneg hε.le (sub_pos.mpr hε').le
    nlinarith only [h]
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [mul_comm (Real.exp (ε / 2))]
  exact hl.trans hh

theorem exists_cutoff (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ B : ℕ, 2 ≤ B ∧ Real.exp (64 * dyadic B) ≤ 1 + ε := by
  let B : ℕ := max 2 ⌈128 / ε⌉₊
  have hb : 128 / ε ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hPow : (B : ℝ) ≤ (2 : ℝ) ^ B := by
    exact_mod_cast (Nat.lt_two_pow_self (n := B)).le
  have he : 64 * dyadic B ≤ ε / 2 := by
    unfold dyadic
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ B)).mpr
    have h₀ := (div_le_iff₀ hε).mp (hb.trans hPow)
    linarith only [h₀]
  exact ⟨B, le_max_left _ _, (Real.exp_le_exp.mpr he).trans (exp_half_error ε hε hε')⟩

theorem initial_allowance (B n : ℕ) (hn : 0 < n) (ε : ℝ)
    (hε : 0 < ε) (h : Real.exp (64 * dyadic B) ≤ 1 + ε) :
    1 / (n : ℝ) ≤ scheduledAllowance B ((1 + ε) / n) n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < 1 + ε := by linarith only [hε]
  unfold scheduledAllowance
  calc
    _ ≤ ((1 + ε) / n) * Real.exp (-(64 * dyadic B)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.exp_pos (64 * dyadic B))).mpr
      have hh := div_le_div_of_nonneg_right h hnR.le
      rw [one_div_mul_eq_div]
      exact hh
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hp.le hnR.le)
      apply Real.exp_le_exp.mpr
      linarith only [(dyadic_pos (clippedLevel B n)).le]

theorem allowance_pos (B : ℕ) (goal : ℝ) (h : 0 < goal) (k : ℕ) :
    0 < scheduledAllowance B goal k := mul_pos h (Real.exp_pos _)

theorem allowance_le_goal (B : ℕ) (goal : ℝ) (h : 0 ≤ goal) (k : ℕ) :
    scheduledAllowance B goal k ≤ goal := by
  apply mul_le_of_le_one_right h
  apply Real.exp_le_one_iff.mpr
  have hh := dyadic_anti (show B ≤ clippedLevel B k from le_max_left _ _)
  linarith only [hh]

theorem small_budget {B k : ℕ} (h : exponent k ≤ B) :
    (k : ℝ) ≤ scheduledCuts B k ∧ 2 * (k : ℝ) ≤ scheduledEvals B k := by
  have hBase : k ≤ baseSize B := by
    have hNat : k < 16 ^ (exponent k + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 16) k
    apply hNat.le.trans
    exact Nat.pow_le_pow_right (by decide : 0 < 16) (Nat.add_le_add_right h 1)
  have hBaseR : (k : ℝ) ≤ baseSize B := by exact_mod_cast hBase
  have hDy : dyadic (clippedLevel B k) ≤ 1 := by
    have h := dyadic_anti (show 0 ≤ clippedLevel B k by omega)
    simpa [dyadic] using h
  constructor
  · unfold scheduledCuts
    linarith only [hBaseR, hDy]
  · unfold scheduledEvals
    have hBig : (2 : ℝ) * baseSize B ≤ (evalMultiplier B : ℝ) := by
      exact_mod_cast (le_max_right 2560 (2 * baseSize B))
    calc
      _ ≤ 2 * (baseSize B : ℝ) := mul_le_mul_of_nonneg_left hBaseR (by norm_num)
      _ ≤ evalMultiplier B := hBig
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _)
        (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem kept_budget {B k l : ℕ} (hB : 2 ≤ B) (active : B < exponent k)
    (positive : 0 < l) (kept : l ≤ threshold k) (goal : ℝ) (hg : 0 < goal) :
    scheduledAllowance B goal k * Real.exp (64 * dyadic (exponent k)) ≤
      scheduledAllowance B goal l ∧
    scheduledCuts B l ≤ keptCuts B k ∧
    scheduledEvals B l ≤ keptEvals B k ∧
    0 ≤ keptCuts B k ∧ 0 ≤ keptEvals B k ∧ l < k := by
  have hShr := shrink positive kept
  have hQ : 0 < exponent k := by omega
  have hPrev : clippedLevel B l ≤ exponent k - 1 := by
    unfold clippedLevel
    apply max_le <;> omega
  have hChild := dyadic_anti hPrev
  rw [dyadic_prev hQ] at hChild
  have hActive : clippedLevel B k = exponent k := max_eq_right active.le
  have hL : exponent l ≤ 3 * exponent k / 4 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by simpa only [Nat.mul_comm] using hShr)
  have hLevelHalf : dyadic (exponent k) ≤ 1 / 2 := by
    have h := dyadic_anti (show 1 ≤ exponent k by omega)
    simpa [dyadic] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold scheduledAllowance
    rw [hActive, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hg.le
    exact Real.exp_le_exp.mpr (by linarith only [hChild])
  · unfold scheduledCuts keptCuts
    linarith only [hChild]
  · unfold scheduledEvals keptEvals
    have hLR : (exponent l : ℝ) ≤ (3 * exponent k / 4 : ℕ) := by exact_mod_cast hL
    exact mul_le_mul_of_nonneg_left (by linarith only [hLR]) (Nat.cast_nonneg _)
  · unfold keptCuts
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (by linarith only [hLevelHalf]))
  · unfold keptEvals
    positivity
  · have hk : 0 < k := by
      by_contra! hK
      have hz : k = 0 := by omega
      simp [hz, exponent] at active
    have hUpper : l < 16 ^ (exponent l + 1) := Nat.lt_pow_succ_log_self (by decide) l
    have hLower : 16 ^ exponent k ≤ k := Nat.pow_log_le_self _ hk.ne'
    exact hUpper.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 16) (by omega)).trans hLower)

theorem combine_budget {B k : ℕ} (hB : 2 ≤ B) (active : B < exponent k) :
    512 * (k : ℝ) * dyadic (exponent k) + keptCuts B k * k ≤ scheduledCuts B k * k ∧
    320 * (k : ℝ) * ((exponent k : ℝ) + 1) + keptEvals B k * k ≤
      scheduledEvals B k * k := by
  have hK : clippedLevel B k = exponent k := max_eq_right active.le
  constructor
  · unfold scheduledCuts keptCuts
    rw [hK]
    apply le_of_eq
    ring
  · let q := exponent k
    let p := 3 * q / 4
    let M : ℝ := evalMultiplier B
    have hDiff : 0 ≤ (q : ℝ) - (p : ℝ) := by
      apply sub_nonneg.mpr
      exact_mod_cast (show p ≤ q by dsimp [p]; omega)
    have hGap : (q : ℝ) + 1 ≤ 8 * ((q : ℝ) - (p : ℝ)) := by
      have hNat : q + 1 + 8 * p ≤ 8 * q := by dsimp [q, p]; omega
      have h := (by exact_mod_cast hNat : (q : ℝ) + 1 + 8 * (p : ℝ) ≤ 8 * (q : ℝ))
      linarith only [h]
    have hM : (2560 : ℝ) ≤ M := by
      change (2560 : ℝ) ≤ evalMultiplier B
      exact_mod_cast (le_max_left 2560 (2 * baseSize B))
    have h320 := mul_le_mul_of_nonneg_left hGap (show (0 : ℝ) ≤ 320 by norm_num)
    have hM' := mul_le_mul_of_nonneg_right hM hDiff
    have hCore : 320 * ((q : ℝ) + 1) + M * ((p : ℝ) + 1) ≤ M * ((q : ℝ) + 1) := by
      linarith only [h320, hM']
    change 320 * (k : ℝ) * ((q : ℝ) + 1) + (M * ((p : ℝ) + 1)) * k ≤ _
    calc
      _ = (320 * ((q : ℝ) + 1) + M * ((p : ℝ) + 1)) * k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCore (Nat.cast_nonneg k)

theorem linear_cuts_log_evals (B : ℕ) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧ ∀ n : ℕ, 2 ≤ n →
      scheduledCuts B n * n ≤ C * n ∧ scheduledEvals B n * n ≤ E * nLogN n := by
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(baseSize B : ℝ) + 512, (2 * (evalMultiplier B : ℝ)) / Real.log 2,
    by positivity, ?_, fun n hn => ?_⟩
  · have hpos : (0 : ℝ) < evalMultiplier B := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2560) (le_max_left _ _))
    positivity
  constructor
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
    unfold scheduledCuts
    linarith only [(dyadic_pos (clippedLevel B n)).le]
  · have h16 : Real.log 2 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    have hn' : 0 < n := by omega
    have hPow : (16 : ℝ) ^ exponent n ≤ n := by exact_mod_cast Nat.pow_log_le_self 16 hn'.ne'
    have hBound := Real.log_le_log (by positivity : 0 < (16 : ℝ) ^ exponent n) hPow
    rw [Real.log_pow] at hBound
    have hq : (exponent n : ℝ) * Real.log 2 ≤ Real.log n :=
      (mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg _)).trans hBound
    have h2 : Real.log 2 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hCoef : (exponent n : ℝ) + 1 ≤ 2 * (Real.log n / Real.log 2) := by
      have hp := (le_div_iff₀ hLog2).mpr hq
      have h₁ := (le_div_iff₀ hLog2).mpr (by simpa using h2 : (1 : ℝ) * Real.log 2 ≤ _)
      linarith only [hp, h₁]
    unfold scheduledEvals nLogN
    calc
      _ ≤ ((evalMultiplier B : ℝ) * (2 * (Real.log n / Real.log 2))) * n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoef (Nat.cast_nonneg _))
          (Nat.cast_nonneg n)
      _ = _ := by ring

end CutEvalTradeoff.Upper.BurntBudget
