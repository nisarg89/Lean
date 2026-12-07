import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two positive regularizers with arbitrarily small combined error

The KKM baseline stays fixed. Given one admissible score perturbation,
choose a smaller positive perturbation and dual regularizer so that their
combined finite-dimensional error is below any prescribed tolerance.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem exists_small_regularization_error
    (n : ℕ) (hn : 0 < n)
    (C D eps₀ δ : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (heps₀ : 0 < eps₀) (hδ : 0 < δ) :
    ∃ eps lam : ℝ, 0 < eps ∧ eps ≤ eps₀ ∧ 0 < lam ∧
      (n : ℝ) * (lam * C + eps * D) ≤ δ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let t : ℝ := δ / ((n : ℝ) * (C + D + 1))
  have hden : 0 < (n : ℝ) * (C + D + 1) := by positivity
  have ht : 0 < t := div_pos hδ hden
  let eps := min eps₀ t
  have heps : 0 < eps := lt_min heps₀ ht
  have heps₀' : eps ≤ eps₀ := min_le_left _ _
  have hepsT : eps ≤ t := min_le_right _ _
  have hEq : (n : ℝ) * t * (C + D + 1) = δ := by
    dsimp [t]
    field_simp [ne_of_gt hden]
  have hPart : t * C + eps * D ≤ t * (C + D) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hepsT) hD]
  have hSum : (n : ℝ) * (t * C + eps * D) ≤
      (n : ℝ) * (t * (C + D)) :=
    mul_le_mul_of_nonneg_left hPart hnR.le
  have hLast : (n : ℝ) * (t * (C + D)) ≤ δ := by
    have hnt : 0 ≤ (n : ℝ) * t := mul_nonneg hnR.le ht.le
    nlinarith [hEq]
  exact ⟨eps, t, heps, heps₀', ht, hSum.trans hLast⟩

end FairDivision.Optimization
