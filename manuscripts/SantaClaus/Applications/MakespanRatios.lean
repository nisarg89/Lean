import SantaClaus.Applications.MakespanBounds

/-! Constants for the grouped makespan tests. Both choices leave enough
slack for the manuscript's expected-cost argument. -/
noncomputable section
namespace SantaClaus

theorem scheduleMargin {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ K H A : ℕ, 0 < K →
      (2:ℝ)^(c*H/(K:ℝ)^3) ≤ A → B*K^3 ≤ H → 2/ε ≤ A := by
  obtain ⟨b, hb⟩ := exists_nat_ge (2/ε)
  obtain ⟨B, hB⟩ := exists_nat_ge ((b:ℝ)/c)
  have hb₀ : (0:ℝ) < b := lt_of_lt_of_le (by positivity) hb
  have hB₀ : (0:ℝ) < B := lt_of_lt_of_le (by positivity) hB
  refine ⟨B, by exact_mod_cast hB₀, ?_⟩
  intro K H A hK hl h
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hh : (B:ℝ)*K^3 ≤ H := by exact_mod_cast h
  have hb' : (b:ℝ) ≤ (2:ℝ)^b := by
    exact_mod_cast (show b < 2^b from Nat.lt_two_pow_self).le
  apply (hb.trans hb').trans
  apply le_trans _ hl
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hB) (pow_nonneg hk.le 3),
    mul_le_mul_of_nonneg_left hh hc.le]

-- uses: scheduleMargin
theorem groupedScheduleMargin {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ K H A : ℕ, 0 < K →
      (2:ℝ)^(c*H/(K:ℝ)^3) ≤ A →
      (∀ k : ℕ, K ≤ k^2 → B*k^6 ≤ H → 2/ε ≤ A) ∧
      (∀ N t : ℕ, K ≤ t → t^4 ≤ N → B*N ≤ H*t → 2/ε ≤ A) := by
  obtain ⟨B, hB, margin⟩ := scheduleMargin hc he
  refine ⟨B, hB, ?_⟩
  intro K H A hK hl
  constructor
  · intro k hk h
    apply margin K H A hK hl
    apply le_trans _ h
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hk 3).trans_eq (by ring))
  · intro N t ht hn h
    apply margin K H A hK hl
    apply Nat.le_of_mul_le_mul_right _ (hK.trans_le ht)
    calc
      B*K^3*t ≤ B*t^3*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left ht 3))
      _ = B*t^4 := by ring
      _ ≤ H*t := (Nat.mul_le_mul_left B hn).trans h

-- uses: schedTest_decides
theorem scheduleApproxOutput {ε : ℝ} (he : 0 < ε)
    (alg : SchedApprox twoTimes (2-ε)) :
    ∃ (M : Machine) (Q d : ℕ), ∀ x s A D, SchedGap x s A D → 2/ε ≤ A →
      ∃ a, eligible s a ∧
        Runs M (schedBits s) (schedOut s a) ((Q:ℝ)*((schedBits s).length+1:ℝ)^d) ∧
        (schedTest (makespan s a) A = true ↔ gapYes x) := by
  obtain ⟨M, Q, d, hM⟩ := alg
  refine ⟨M, Q, d, ?_⟩
  intro x s A D gap hA
  obtain ⟨_, hr, a, rfl, ha, hb⟩ := hM ⟨s, gap.1⟩
  have hl : 1/ε ≤ A := le_trans (div_le_div_of_nonneg_right (by norm_num) he.le) hA
  exact ⟨a, ha, hr, schedTest_decides gap he hl a ha hb⟩

end SantaClaus
