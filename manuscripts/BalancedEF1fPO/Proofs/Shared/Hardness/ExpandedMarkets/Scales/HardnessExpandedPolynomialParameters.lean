import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedPolynomialCopyCount
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedFixedParameters
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetAlgebra
import Mathlib.Tactic

/-!
# Fixed polynomial parameters for the FE hardness market

This strengthens the numerical existence result by choosing `k` through
an explicit quadratic expression in the source size. The constants `d`,
`T`, and `C` are fixed once `ζ` is fixed. In particular, the quantifier
order is suitable for the polynomial reduction in Section 4.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Choose all Section 4 scales with a polynomial copy count. -/
theorem exists_expandedRecovery_polynomialParameters
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ d T C : ℕ, 0 < d ∧ 0 < T ∧
      ∀ n : ℕ,
        let k := expandedPolynomialCopyCount d T C n
        let ρ : ℝ := min (ζ / 100) (1 / 100)
        let M : ℝ := 144 * (d : ℝ)
        let e : ℝ := expandedRecoveryEnvyTolerance M ρ T
        let c : ℝ := expandedRecoveryRobustTolerance M ρ
        0 < k ∧ d ∣ k ∧ 2 * T ≤ k ∧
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
  obtain ⟨hρ, hρsmall, hρζ, hθsmall, hθζ,
    hTlarge⟩ := hfixed
  have hdreal : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hM : 1 ≤ M := by
    have hdone : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [M]
    nlinarith
  obtain ⟨C, hC⟩ :=
    exists_expandedRecovery_polynomialCoefficient
      hd (by linarith : 0 ≤ M) hζ
  let e : ℝ := expandedRecoveryEnvyTolerance M ρ T
  let c : ℝ := expandedRecoveryRobustTolerance M ρ
  have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTone : (1 : ℝ) ≤ T := by exact_mod_cast hT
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
  refine ⟨d, T, C, hd, hT, ?_⟩
  intro n
  let k := expandedPolynomialCopyCount d T C n
  have hcopy := expandedPolynomialCopyCount_spec
    n d T C hd M ζ (by linarith : 0 ≤ M) hζ hC
  change 0 < k ∧ d ∣ k ∧ 2 * T ≤ k ∧
    interpolationCount n T + 1 < k ∧
    100 * M * (2 * (n : ℝ) + 1) *
      ((interpolationCount n T : ℝ) + 1) ≤
        ζ * (k : ℝ) at hcopy
  obtain ⟨hk, hdiv, hTtwo, hgap, hcopyBudget⟩ := hcopy
  change 0 < k ∧ d ∣ k ∧ 2 * T ≤ k ∧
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
        ζ * (k : ℝ)
  exact ⟨hk, hdiv, hTtwo, hρ, hρsmall, hρζ,
    hθsmall, hθζ, he0, hesmall, heζ, hc0,
    hcsmall, hσsmall, hbudget, hgap, hcopyBudget⟩

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

open FairDivision.Finite

/-- The target fairness and robustness promises at the explicit
polynomial copy count. -/
def IsPolynomialExpandedRobustAllocation
    (d T C n : ℕ) (u : Fin n → Fin n → ℝ) (ζ : ℝ)
    (x : Fin (expandedAgentCount n
      (expandedPolynomialCopyCount d T C n) T) →
      Fin (expandedAgentCount n
        (expandedPolynomialCopyCount d T C n) T) → ℝ) : Prop :=
  let k := expandedPolynomialCopyCount d T C n
  let ρ : ℝ := min (ζ / 100) (1 / 100)
  let M : ℝ := 144 * (d : ℝ)
  let e : ℝ := expandedRecoveryEnvyTolerance M ρ T
  let c : ℝ := expandedRecoveryRobustTolerance M ρ
  IsMatchingFractional x ∧
    AdditiveEF e (expandedSquareValueExplicit (d := d) u) x ∧
    commonGainSup (expandedSquareValueExplicit (d := d) u) x ≤
      c / (expandedAgentCount n k T : ℝ)


end FairDivision.FE.Hardness
