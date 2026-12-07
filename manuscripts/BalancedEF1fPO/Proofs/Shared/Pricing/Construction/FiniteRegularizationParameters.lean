import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Explicit finite parameters for FE PPAD membership

These are the numerical choices in the membership proof.  The module
establishes the strict margins needed to extract exact fairness and preserve
efficiency. The analytic price, flow, and consolidation arguments that use
them are separate proof obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The paper fixes the desired approximate residual at one quarter. -/
def membershipGamma : ℚ := 1 / 4

theorem membershipGamma_pos : 0 < membershipGamma := by
  norm_num [membershipGamma]

/-- The paper's lower bound on every welfare weight, with `H` and `K`
the uniform residual and bundle-utility bounds. -/
def membershipRho (n : ℕ) (H K : ℚ) : ℚ :=
  membershipGamma /
    (4 * (n : ℚ) *
      (membershipGamma + H + (((n - 1 : ℕ) : ℚ) * K)))

theorem membershipRho_pos (n : ℕ) (H K : ℚ)
    (hn : 0 < n) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    0 < membershipRho n H K := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hC : 0 < membershipGamma + H +
      (((n - 1 : ℕ) : ℚ) * K) := by
    have hnk : (0 : ℚ) ≤ (n - 1 : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hnk hK, membershipGamma_pos]
  unfold membershipRho
  exact div_pos membershipGamma_pos (by positivity)

/-- The smallest of the paper's three finite slack budgets. -/
def membershipDelta (n D : ℕ) (ρ : ℚ) : ℚ :=
  min (ρ / 32)
    (min (membershipGamma / (8 * (n : ℚ) * (n + 3)))
      (ρ / (4 * (D : ℚ))))

theorem membershipDelta_pos (n D : ℕ) (ρ : ℚ)
    (hn : 0 < n) (hD : 0 < D) (hρ : 0 < ρ) :
    0 < membershipDelta n D ρ := by
  unfold membershipDelta
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  apply lt_min (div_pos hρ (by norm_num))
  apply lt_min
  · exact div_pos membershipGamma_pos (by positivity)
  · exact div_pos hρ (by positivity)

theorem membershipDelta_le_rho32 (n D : ℕ) (ρ : ℚ) :
    membershipDelta n D ρ ≤ ρ / 32 := by
  exact min_le_left _ _

theorem membershipDelta_le_rho4D (n D : ℕ) (ρ : ℚ) :
    membershipDelta n D ρ ≤ ρ / (4 * (D : ℚ)) := by
  exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- The integer-residual extraction threshold in the paper. -/
theorem membership_fairness_lt_one (n D : ℕ) (ρ : ℚ)
    (hρ : 0 < ρ) :
    membershipGamma + 4 * membershipDelta n D ρ / ρ < 1 := by
  have hδ := membershipDelta_le_rho32 n D ρ
  have hbound : 4 * membershipDelta n D ρ / ρ ≤ 1 / 8 := by
    apply (div_le_iff₀ hρ).mpr
    linarith
  norm_num [membershipGamma] at *
  linarith

/-- The finite slack remains below the quantitative Pareto gap. -/
theorem membership_efficiency_margin (n D : ℕ) (ρ : ℚ)
    (hD : 0 < D) (hρ : 0 < ρ) :
    membershipDelta n D ρ / 2 < ρ / (D : ℚ) := by
  have hδ := membershipDelta_le_rho4D n D ρ
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have h4D : (0 : ℚ) < 4 * (D : ℚ) := by positivity
  have hδmul : membershipDelta n D ρ * (4 * (D : ℚ)) ≤ ρ :=
    (le_div_iff₀ h4D).mp hδ
  have hδD : membershipDelta n D ρ * (D : ℚ) ≤ ρ / 4 := by
    nlinarith
  apply (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hDq).mpr
  nlinarith

/-- The quadratic and prefix penalties each use half the chosen slack. -/
theorem membership_slack_split (δ C_D C_Φ : ℚ)
    (hCD : 0 < C_D) (hCΦ : 0 < C_Φ) :
    (δ / (2 * C_D)) * C_D +
      (δ / (2 * C_Φ)) * C_Φ = δ := by
  field_simp
  ring

end FairDivision.FE
