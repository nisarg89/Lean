import SantaClaus.Hardness.ListTimes

/-! Eventual domination suffices for the uniform SAT time bound. -/
noncomputable section
namespace SantaClaus.SATTimeBounds
open Filter

-- uses: ListTimes.extend
theorem mono {f g : ℕ → ℝ} (hf : SATExp f) (hg : ∀ n, 0 ≤ g n)
    (h : ∀ᶠ n in atTop, f n ≤ g n) : SATExp g := by
  obtain ⟨M,C,d,hM⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let e n := (C:ℝ) * ((2:ℝ)^f n)^d
  let K := ⌈∑ n ∈ Finset.range N, e n⌉₊
  refine ⟨M,C+K,d,?_⟩
  intro s
  apply ListTimes.extend (hM s)
  let n := satSize s
  change e n ≤ ((C+K:ℕ):ℝ) * ((2:ℝ)^g n)^d
  rcases lt_or_ge n N with hn|hn
  · have h₀ i (_ : i ∈ Finset.range N) : 0 ≤ e i := by unfold e; positivity
    have h₁ : e n ≤ (K:ℝ) :=
      (Finset.single_le_sum h₀ (Finset.mem_range.mpr hn)).trans (Nat.le_ceil _)
    apply (h₁.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))).trans
    exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_pow₀ (Real.one_le_rpow (by norm_num) (hg n)))
  · exact mul_le_mul (Nat.cast_le.mpr (Nat.le_add_right _ _))
      (pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hN n hn)) d)
      (by positivity) (Nat.cast_nonneg _)

-- uses:
theorem fraction {ε : ℝ} (hε : 0 < ε) : 0 < 3 / (3+ε) ∧ 3 / (3+ε) < 1 := by
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

end SantaClaus.SATTimeBounds
