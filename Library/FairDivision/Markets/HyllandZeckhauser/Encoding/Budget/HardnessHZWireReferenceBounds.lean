import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireHighNumerics

/-!
# Feasible two-price wire benchmarks

A wire buyer values the source low good at one half and the target high good
at one. When the low price is at least one, a low-only fraction plus a free
zero-value balancing good is feasible. Below one, a mixed low/high unit
bundle spends exactly one. These are the manuscript's two wire-demand cases.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Low price at least one: buy a `1/q` fraction of a low good and fill
unused mass with a free zero-value good. -/
theorem hzWireLowDear_budgetBenchmark {A : ℕ}
    (u p : Fin A → ℝ) (gL g₀ : Fin A)
    (hneq : gL ≠ g₀)
    (q : ℝ) (hq : 1 ≤ q)
    (hpL : p gL = q) (hp₀ : p g₀ = 0)
    (huL : u gL = 1 / 2) (hu₀ : u g₀ = 0) :
    ∃ y : Fin A → ℝ,
      IsHZBudgetBundle p y ∧
      (∑ g : Fin A, y g * u g) = 1 / (2 * q) := by
  classical
  have hqpos : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hinv0 : 0 ≤ 1 / q := by positivity
  have hinv1 : 1 / q ≤ 1 := by
    apply (div_le_iff₀ hqpos).2
    nlinarith
  let y : Fin A → ℝ := fun g =>
    if g = gL then 1 / q else if g = g₀ then 1 - 1 / q else 0
  have hy0 : ∀ g, 0 ≤ y g := by
    intro g
    by_cases hgL : g = gL
    · subst g
      simpa only [y, if_pos rfl, ↓reduceIte] using hinv0
    · by_cases hg₀ : g = g₀
      · subst g
        simpa only [y, if_neg (Ne.symm hneq), if_pos rfl, ↓reduceIte] using sub_nonneg.mpr hinv1
      · simp [y, hgL, hg₀]
  have hy (g : Fin A) : y g =
      (if g = gL then 1 / q else 0) +
        (if g = g₀ then 1 - 1 / q else 0) := by
    by_cases hL : g = gL
    · subst g
      simp [y, hneq]
    · simp [y, hL]
  have hmass : (∑ g : Fin A, y g) = 1 := by
    simp_rw [hy]
    simp [Finset.sum_add_distrib]
  have hcost : (∑ g : Fin A, p g * y g) ≤ 1 := by
    have heq : (∑ g : Fin A, p g * y g) =
        p gL / q + p g₀ * (1 - 1 / q) := by
      simp_rw [hy, mul_add, mul_ite, mul_zero]
      simp [Finset.sum_add_distrib, div_eq_mul_inv]
    rw [heq, hpL, hp₀]
    simp [hqne]
  have hvalue : (∑ g : Fin A, y g * u g) = 1 / (2 * q) := by
    have heq : (∑ g : Fin A, y g * u g) =
        (1 / q) * u gL + (1 - 1 / q) * u g₀ := by
      simp_rw [hy, add_mul, ite_mul, zero_mul]
      simp [Finset.sum_add_distrib]
    rw [heq, huL, hu₀]
    ring
  exact ⟨y, ⟨hy0, hmass, hcost⟩, hvalue⟩

/-- Low price below one: an exact unit-mass mixed bundle of the low and
high goods, spending exactly one. -/
theorem hzWireLowCheap_budgetBenchmark {A : ℕ}
    (u p : Fin A → ℝ) (gL gH : Fin A)
    (hneq : gL ≠ gH)
    (q P : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hP : 7 / 2 ≤ P)
    (hpL : p gL = q) (hpH : p gH = P)
    (huL : u gL = 1 / 2) (huH : u gH = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ (P - q) * t = 1 - q ∧
      ∃ y : Fin A → ℝ,
        IsHZBudgetBundle p y ∧
        (∑ g : Fin A, y g * u g) = (1 + t) / 2 := by
  classical
  have hden : 0 < P - q := by linarith
  have hdenne : P - q ≠ 0 := ne_of_gt hden
  let t : ℝ := (1 - q) / (P - q)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ hden).2
    linarith
  have hmix : (P - q) * t = 1 - q := by
    dsimp [t]
    field_simp [hdenne]
  let y : Fin A → ℝ := fun g =>
    if g = gH then t else if g = gL then 1 - t else 0
  have hy0 : ∀ g, 0 ≤ y g := by
    intro g
    by_cases hgH : g = gH
    · subst g
      simpa only [y, if_pos rfl, ↓reduceIte] using ht0
    · by_cases hgL : g = gL
      · subst g
        simpa only [y, if_neg hneq, if_pos rfl, ↓reduceIte] using sub_nonneg.mpr ht1
      · simp [y, hgH, hgL]
  have hy (g : Fin A) : y g =
      (if g = gH then t else 0) + (if g = gL then 1 - t else 0) := by
    by_cases hH : g = gH
    · subst g
      simp [y, Ne.symm hneq]
    · simp [y, hH]
  have hmass : (∑ g : Fin A, y g) = 1 := by
    simp_rw [hy]
    simp [Finset.sum_add_distrib]
  have hcost : (∑ g : Fin A, p g * y g) ≤ 1 := by
    have heq : (∑ g : Fin A, p g * y g) =
        p gH * t + p gL * (1 - t) := by
      simp_rw [hy, mul_add, mul_ite, mul_zero]
      simp [Finset.sum_add_distrib]
    rw [heq, hpH, hpL]
    nlinarith [hmix]
  have hvalue : (∑ g : Fin A, y g * u g) = (1 + t) / 2 := by
    have heq : (∑ g : Fin A, y g * u g) =
        t * u gH + (1 - t) * u gL := by
      simp_rw [hy, add_mul, ite_mul, zero_mul]
      simp [Finset.sum_add_distrib]
    rw [heq, huH, huL]
    ring
  exact ⟨t, ht0, hmix, y, ⟨hy0, hmass, hcost⟩, hvalue⟩

end FairDivision.FE.Hardness
