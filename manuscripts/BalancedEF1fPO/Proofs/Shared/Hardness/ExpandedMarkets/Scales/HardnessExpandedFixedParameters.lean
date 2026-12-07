import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetAlgebra
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCounts
import Mathlib.Tactic

/-!
# Fixed scales and copy count for the expanded FE market

The dimension denominator and interpolation length depend only on the
fixed rational approximation target. The copy count can then be chosen
for the source size. These are the manuscript's numerical inequalities,
expressed as separate reusable lemmas.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Choose the reciprocal dimension parameter `θ = 1/d` and the
interpolation length `T` as in the paper. Both are independent of the
source instance size `n`. -/
theorem exists_expandedRecovery_fixedScales
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ d T : ℕ, 0 < d ∧ 0 < T ∧
      let ρ : ℝ := min (ζ / 100) (1 / 100)
      let M : ℝ := 144 * (d : ℝ)
      0 < ρ ∧ ρ ≤ 1 / 100 ∧ ρ ≤ ζ / 100 ∧
      1 / (d : ℝ) ≤ 1 / 1200 ∧
      1 / (d : ℝ) ≤ ζ / 100 ∧
      100 * M / ρ ≤ (T : ℝ) := by
  have hζ100 : 0 < ζ / 100 := by positivity
  let ρ : ℝ := min (ζ / 100) (1 / 100)
  have hρ : 0 < ρ := lt_min hζ100 (by norm_num)
  have hρsmall : ρ ≤ 1 / 100 := min_le_right _ _
  have hρζ : ρ ≤ ζ / 100 := min_le_left _ _
  obtain ⟨d, hdlarge⟩ :=
    exists_nat_gt (max (1200 : ℝ) (100 / ζ))
  have hd1200 : (1200 : ℝ) < d :=
    lt_of_le_of_lt (le_max_left _ _) hdlarge
  have hdζ : 100 / ζ < (d : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hdlarge
  have hdreal : (0 : ℝ) < d := by linarith
  have hd : 0 < d := Nat.cast_pos.mp hdreal
  have hθsmall : 1 / (d : ℝ) ≤ 1 / 1200 := by
    apply (div_le_div_iff₀ hdreal (by norm_num : (0 : ℝ) < 1200)).2
    nlinarith [hd1200]
  have hθζ : 1 / (d : ℝ) ≤ ζ / 100 := by
    apply (div_le_div_iff₀ hdreal (by norm_num : (0 : ℝ) < 100)).2
    have h := (div_lt_iff₀ hζ).1 hdζ
    nlinarith
  let M : ℝ := 144 * (d : ℝ)
  obtain ⟨T, hTlarge⟩ :=
    exists_nat_gt (max (1 : ℝ) (100 * M / ρ))
  have hTreal : (0 : ℝ) < T :=
    lt_trans (by norm_num : (0 : ℝ) < 1) <|
      lt_of_le_of_lt (le_max_left _ _) hTlarge
  have hT : 0 < T := Nat.cast_pos.mp hTreal
  have hTbound : 100 * M / ρ ≤ (T : ℝ) :=
    le_trans (le_max_right _ _) (le_of_lt hTlarge)
  refine ⟨d, T, hd, hT, ?_⟩
  dsimp only
  exact ⟨hρ, hρsmall, hρζ, hθsmall, hθζ, hTbound⟩

/-- A copy count divisible by `d`, with enough consecutive copies for
interpolation and enough total mass to absorb the rounding error. -/
theorem exists_expandedRecovery_copyCount
    (n d T : ℕ) (hd : 0 < d)
    (M ζ : ℝ) (hM : 0 ≤ M) (hζ : 0 < ζ) :
    ∃ k : ℕ, 0 < k ∧ d ∣ k ∧ 2 * T ≤ k ∧
      interpolationCount n T + 1 < k ∧
      100 * M * (2 * (n : ℝ) + 1) *
        ((interpolationCount n T : ℝ) + 1) ≤
          ζ * (k : ℝ) := by
  let I : ℕ := interpolationCount n T
  let B : ℝ :=
    100 * M * (2 * (n : ℝ) + 1) * ((I : ℝ) + 1) / ζ
  obtain ⟨q, hq⟩ :=
    exists_nat_gt (max ((2 * T : ℕ) : ℝ)
      (max (((I + 1 : ℕ) : ℝ)) B))
  have hqT : ((2 * T : ℕ) : ℝ) < (q : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hq
  have hqI : (((I + 1 : ℕ) : ℝ)) < (q : ℝ) :=
    lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hqB : B < (q : ℝ) :=
    lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  let k : ℕ := d * (q + 1)
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hqnonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqk : (q : ℝ) < (k : ℝ) := by
    dsimp [k]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hdreal)
      (add_nonneg hqnonneg (by norm_num : (0 : ℝ) ≤ 1))]
  have hk : 0 < k := by
    dsimp [k]
    exact Nat.mul_pos hd (Nat.succ_pos q)
  have hdiv : d ∣ k := ⟨q + 1, rfl⟩
  have hTtwo : 2 * T ≤ k := by
    have h : ((2 * T : ℕ) : ℝ) ≤ (k : ℝ) :=
      le_of_lt (lt_trans hqT hqk)
    exact_mod_cast h
  have hgap : I + 1 < k := by
    have h : (((I + 1 : ℕ) : ℝ)) < (k : ℝ) :=
      lt_trans hqI hqk
    exact_mod_cast h
  have hbudget :
      100 * M * (2 * (n : ℝ) + 1) * ((I : ℝ) + 1) ≤
        ζ * (k : ℝ) := by
    have hscaled := (div_lt_iff₀ hζ).1 hqB
    nlinarith [hscaled, mul_lt_mul_of_pos_left hqk hζ]
  exact ⟨k, hk, hdiv, hTtwo, by simpa only [I] using hgap,
    by simpa only [I] using hbudget⟩

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- The complete numerical parameter package required by
`exists_restrictedHZ_of_expandedRobustAllocation`.  Its existential
quantifiers are intentionally outside the source allocation: the
reduction fixes these numbers before asking for an allocation. -/
theorem exists_expandedRecovery_parameters
    (n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ d T k : ℕ,
      let ρ : ℝ := min (ζ / 100) (1 / 100)
      let M : ℝ := 144 * (d : ℝ)
      let e : ℝ := expandedRecoveryEnvyTolerance M ρ T
      let c : ℝ := expandedRecoveryRobustTolerance M ρ
      0 < d ∧ 0 < T ∧ 0 < k ∧ d ∣ k ∧ 2 * T ≤ k ∧
      0 < ρ ∧ ρ ≤ 1 / 100 ∧ ρ ≤ ζ / 100 ∧
      1 / (d : ℝ) ≤ 1 / 1200 ∧
      1 / (d : ℝ) ≤ ζ / 100 ∧
      0 ≤ e ∧ e ≤ 1 / 1200 ∧ e ≤ ζ / 100 ∧
      0 ≤ c ∧ c ≤ (1 / 24 : ℝ) / 2 ∧
      M * c ≤ ρ / 10000 ∧
      2 * M * (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) +
        8 * (M * c) ≤ ρ ∧
      interpolationCount n T + 1 < k ∧
      100 * M * (2 * (n : ℝ) + 1) *
        ((interpolationCount n T : ℝ) + 1) ≤
          ζ * (k : ℝ) := by
  obtain ⟨d, T, hd, hT, hfixed⟩ :=
    exists_expandedRecovery_fixedScales hζ
  let ρ : ℝ := min (ζ / 100) (1 / 100)
  let M : ℝ := 144 * (d : ℝ)
  change 0 < ρ ∧ ρ ≤ 1 / 100 ∧ ρ ≤ ζ / 100 ∧
    1 / (d : ℝ) ≤ 1 / 1200 ∧
    1 / (d : ℝ) ≤ ζ / 100 ∧
    100 * M / ρ ≤ (T : ℝ) at hfixed
  obtain ⟨hρ, hρsmall, hρζ, hθsmall, hθζ, hTlarge⟩ := hfixed
  have hdreal : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hM : 1 ≤ M := by
    have hdone : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [M]
    nlinarith
  have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTone : (1 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨k, hk, hdiv, hTtwo, hgap, hcopyBudget⟩ :=
    exists_expandedRecovery_copyCount n d T hd M ζ
      (by linarith : 0 ≤ M) hζ
  let e : ℝ := expandedRecoveryEnvyTolerance M ρ T
  let c : ℝ := expandedRecoveryRobustTolerance M ρ
  have heζ : e ≤ ζ / 100 :=
    expandedRecoveryEnvyTolerance_le_target hM hρ hTone hρζ
  have hnumbudget :=
    expandedRecovery_minChoices_budget
      (M := M) (ρ := ρ) (T := T) hM hρ hT hTlarge
  change 0 ≤ e ∧ e ≤ 1 / 1200 ∧
    0 ≤ c ∧ c ≤ (1 / 24 : ℝ) / 2 ∧
    M * c ≤ ρ / 10000 ∧
    2 * M * (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) +
      8 * (M * c) ≤ ρ at hnumbudget
  obtain ⟨he0, hesmall, hc0, hcsmall,
    hσsmall, hbudget⟩ := hnumbudget
  refine ⟨d, T, k, ?_⟩
  change 0 < d ∧ 0 < T ∧ 0 < k ∧ d ∣ k ∧
    2 * T ≤ k ∧ 0 < ρ ∧ ρ ≤ 1 / 100 ∧
    ρ ≤ ζ / 100 ∧ 1 / (d : ℝ) ≤ 1 / 1200 ∧
    1 / (d : ℝ) ≤ ζ / 100 ∧
    0 ≤ e ∧ e ≤ 1 / 1200 ∧ e ≤ ζ / 100 ∧
    0 ≤ c ∧ c ≤ (1 / 24 : ℝ) / 2 ∧
    M * c ≤ ρ / 10000 ∧
    2 * M * (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) +
      8 * (M * c) ≤ ρ ∧
    interpolationCount n T + 1 < k ∧
    100 * M * (2 * (n : ℝ) + 1) *
      ((interpolationCount n T : ℝ) + 1) ≤ ζ * (k : ℝ)
  exact ⟨hd, hT, hk, hdiv, hTtwo, hρ, hρsmall, hρζ,
    hθsmall, hθζ, he0, hesmall, heζ, hc0, hcsmall,
    hσsmall, hbudget, hgap, hcopyBudget⟩

end FairDivision.FE.Hardness
