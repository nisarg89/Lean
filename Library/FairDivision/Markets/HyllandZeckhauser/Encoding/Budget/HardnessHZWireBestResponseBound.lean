import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireRowSums
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireReferenceBounds

/-!
# Wire high spending from exact HZ best response and two benchmarks

This is the finite-market interface between the explicit benchmark bundles
and the two-case numerical estimate. It assumes only exact two-group row
identities and benchmark existence; the named threshold market supplies
these in a separate module.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Approximate best response to both feasible benchmark bundles bounds the
wire buyer's expenditure on the high group. -/
theorem hzWireHighSpend_le_of_HZBenchmarks {A : ℕ}
    (ε P q δ H L : ℝ)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (i : Fin A)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hP : 7 / 2 ≤ P)
    (hq0 : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hqlower : 1 - δ - 59 * ε ≤ q)
    (hH : 0 ≤ H)
    (hvalue : crossValue u x i i = H + L / 2)
    (hspending : matchingSpending p x i = P * H + q * L)
    (hdear : 1 ≤ q → ∃ y : Fin A → ℝ,
      IsHZBudgetBundle p y ∧
      (∑ g : Fin A, y g * u i g) = 1 / (2 * q))
    (hcheap : q < 1 → ∃ t : ℝ,
      0 ≤ t ∧ (P - q) * t = 1 - q ∧
      ∃ y : Fin A → ℝ,
        IsHZBudgetBundle p y ∧
        (∑ g : Fin A, y g * u i g) = (1 + t) / 2) :
    P * H ≤ (3 / 2) * δ + 99 * ε := by
  rcases hHZ with ⟨_, _, _, hbudgetAll, hbestAll, _⟩
  have hbudget : P * H + q * L ≤ 1 + ε := by
    rw [← hspending]
    exact hbudgetAll i
  have hdearIneq : 1 ≤ q →
      1 ≤ 2 * q * H + q * L + 2 * q * ε := by
    intro hq
    obtain ⟨y, hy, hyvalue⟩ := hdear hq
    have hbest := hbestAll i y hy
    rw [hyvalue, hvalue] at hbest
    have hqpos : 0 < q := by linarith
    have hqne : q ≠ 0 := ne_of_gt hqpos
    have hscaled := mul_le_mul_of_nonneg_left hbest (by linarith : 0 ≤ 2 * q)
    have hcancel : (2 * q) * (1 / (2 * q)) = 1 := by
      field_simp [hqne]
    nlinarith [hscaled, hcancel]
  have hcheapIneq : q < 1 → ∃ t : ℝ,
      0 ≤ t ∧ (P - q) * t = 1 - q ∧
        1 + t ≤ 2 * H + L + 2 * ε := by
    intro hq
    obtain ⟨t, ht, hmix, y, hy, hyvalue⟩ := hcheap hq
    have hbest := hbestAll i y hy
    rw [hyvalue, hvalue] at hbest
    refine ⟨t, ht, hmix, ?_⟩
    nlinarith [hbest]
  exact hzWireHighSpend_le_of_benchmarks
    ε P q δ H L hε hδ hP hq0 hqhi hqlower
    hH hbudget hdearIneq hcheapIneq

end FairDivision.FE.Hardness
