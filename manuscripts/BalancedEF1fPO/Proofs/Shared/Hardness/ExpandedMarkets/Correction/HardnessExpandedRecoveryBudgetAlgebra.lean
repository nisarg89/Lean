import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedRobustSourceHZ
import Mathlib.Tactic

/-!
# Numerical budget for the expanded-market recovery

The paper chooses `T` above `100 M / ρ`, the envy tolerance below
`ρ / (1000 M T)`, and the robustness tolerance below `ρ / (10000 M)`.
This file records the arithmetic behind its aggregate error bound.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The aggregate error inequality used when recovering the source HZ
equilibrium. The generous constants are those of Section 4. -/
theorem expandedRecovery_budget_of_component_bounds
    {M ρ e c T : ℝ}
    (hM : 1 ≤ M) (hρ : 0 < ρ) (hT : 1 ≤ T)
    (hTlarge : 100 * M / ρ ≤ T)
    (he0 : 0 ≤ e) (he : e ≤ ρ / (1000 * M * T))
    (hc0 : 0 ≤ c) (hc : c ≤ ρ / (10000 * M)) :
    2 * M * (2 / T + 6 * T * e + 2 * e) +
      8 * (M * c) ≤ ρ := by
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hMTpos : 0 < M * T := mul_pos hMpos hTpos
  have hdenomE : 0 < 1000 * M * T := by positivity
  have hdenomC : 0 < 10000 * M := by positivity
  have hTscaled : 100 * M ≤ ρ * T := by
    have h := (div_le_iff₀ hρ).1 hTlarge
    nlinarith
  have heScaled : 1000 * M * T * e ≤ ρ :=
    (le_div_iff₀' hdenomE).1 he
  have hcScaled : 10000 * M * c ≤ ρ :=
    (le_div_iff₀' hdenomC).1 hc
  have hMe0 : 0 ≤ M * e := mul_nonneg (le_of_lt hMpos) he0
  have hMeT : M * e ≤ M * T * e := by
    have h := mul_le_mul_of_nonneg_left hT hMe0
    nlinarith
  have hRecip : 4 * M / T ≤ ρ / 25 := by
    apply (div_le_iff₀ hTpos).2
    nlinarith [hTscaled]
  have hMiddle : 12 * M * T * e ≤ 3 * ρ / 250 := by
    nlinarith [heScaled]
  have hEnd : 4 * M * e ≤ ρ / 250 := by
    nlinarith [heScaled, hMeT]
  have hSlack : 8 * M * c ≤ ρ / 1250 := by
    nlinarith [hcScaled]
  have hParts :
      4 * M / T + 12 * M * T * e +
        4 * M * e + 8 * M * c ≤ ρ := by
    nlinarith [hRecip, hMiddle, hEnd, hSlack, hρ]
  convert hParts using 1 <;> ring

/-- The exact `min` choice of the envy tolerance in the manuscript. -/
noncomputable def expandedRecoveryEnvyTolerance (M ρ T : ℝ) : ℝ :=
  min (1 / 1200) (ρ / (1000 * M * T))

/-- The exact `min` choice of the robustness tolerance in the manuscript. -/
noncomputable def expandedRecoveryRobustTolerance (M ρ : ℝ) : ℝ :=
  min ((1 / 24 : ℝ) / 2) (ρ / (10000 * M))

theorem expandedRecoveryEnvyTolerance_bounds
    {M ρ T : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (hT : 0 < T) :
    0 ≤ expandedRecoveryEnvyTolerance M ρ T ∧
      expandedRecoveryEnvyTolerance M ρ T ≤ 1 / 1200 ∧
      expandedRecoveryEnvyTolerance M ρ T ≤
        ρ / (1000 * M * T) := by
  unfold expandedRecoveryEnvyTolerance
  constructor
  · apply le_min (by norm_num)
    exact le_of_lt (div_pos hρ (by positivity))
  constructor
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem expandedRecoveryRobustTolerance_bounds
    {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) :
    0 ≤ expandedRecoveryRobustTolerance M ρ ∧
      expandedRecoveryRobustTolerance M ρ ≤ (1 / 24 : ℝ) / 2 ∧
      expandedRecoveryRobustTolerance M ρ ≤ ρ / (10000 * M) := by
  unfold expandedRecoveryRobustTolerance
  constructor
  · apply le_min (by norm_num)
    exact le_of_lt (div_pos hρ (by positivity))
  constructor
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- The paper's envy tolerance is below the final source error target. -/
theorem expandedRecoveryEnvyTolerance_le_target
    {M ρ T ζ : ℝ}
    (hM : 1 ≤ M) (hρ : 0 < ρ) (hT : 1 ≤ T)
    (hρζ : ρ ≤ ζ / 100) :
    expandedRecoveryEnvyTolerance M ρ T ≤ ζ / 100 := by
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have he := (expandedRecoveryEnvyTolerance_bounds hMpos hρ hTpos).2.2
  have hdenom : 1 ≤ 1000 * M * T := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM)
      (sub_nonneg.mpr hT)]
  exact he.trans ((div_le_self (le_of_lt hρ) hdenom).trans hρζ)

/-- All numerical error conditions supplied by the two `min` choices. -/
theorem expandedRecovery_minChoices_budget
    {M ρ : ℝ} {T : ℕ}
    (hM : 1 ≤ M) (hρ : 0 < ρ) (hT : 0 < T)
    (hTlarge : 100 * M / ρ ≤ (T : ℝ)) :
    let e := expandedRecoveryEnvyTolerance M ρ T
    let c := expandedRecoveryRobustTolerance M ρ
    0 ≤ e ∧ e ≤ 1 / 1200 ∧
    0 ≤ c ∧ c ≤ (1 / 24 : ℝ) / 2 ∧
    M * c ≤ ρ / 10000 ∧
    2 * M * (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) +
      8 * (M * c) ≤ ρ := by
  dsimp
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTone : (1 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨he0, hesmall, heUpper⟩ :=
    expandedRecoveryEnvyTolerance_bounds hMpos hρ hTpos
  obtain ⟨hc0, hcsmall, hcUpper⟩ :=
    expandedRecoveryRobustTolerance_bounds hMpos hρ
  refine ⟨he0, hesmall, hc0, hcsmall, ?_, ?_⟩
  · calc
      M * expandedRecoveryRobustTolerance M ρ ≤
          M * (ρ / (10000 * M)) :=
        mul_le_mul_of_nonneg_left hcUpper (le_of_lt hMpos)
      _ = ρ / 10000 := by
        have hMne : M ≠ 0 := ne_of_gt hMpos
        field_simp [hMne]
        <;> ring
  · exact expandedRecovery_budget_of_component_bounds hM hρ
      hTone hTlarge he0 heUpper hc0 hcUpper

end FairDivision.FE.Hardness
