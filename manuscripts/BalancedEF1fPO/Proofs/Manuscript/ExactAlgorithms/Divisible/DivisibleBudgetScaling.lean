import FairDivision.Markets.FiniteAllocations.DivisibleBudgetRow

/-!
# Continuous scaling into the pseudo-market budget set

A feasible row at one price can be scaled into the budget set at every nearby
price. At a price where the row is already affordable, the scaling factor is
one. This is the constructive lower-hemicontinuity ingredient for the budget
correspondence in the joint pseudo-market fixed-point proof.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A positive-budget radial scaling factor for a fixed bundle. -/
noncomputable def divisibleBudgetScaleFactor {m : ℕ} (budget : ℝ)
    (p z : Fin m → ℝ) : ℝ :=
  budget / max budget (divisibleBundleCost p z)

private theorem divisibleBudgetScaleFactor_bounds {m : ℕ}
    {budget : ℝ} (hbudget : 0 < budget) (p z : Fin m → ℝ) :
    0 ≤ divisibleBudgetScaleFactor budget p z ∧
      divisibleBudgetScaleFactor budget p z ≤ 1 := by
  have hden : 0 < max budget (divisibleBundleCost p z) :=
    lt_of_lt_of_le hbudget (le_max_left _ _)
  constructor
  · exact div_nonneg hbudget.le hden.le
  · exact (div_le_one hden).2 (le_max_left _ _)

/-- Scaling by the radial factor preserves the mass and nonnegativity bounds. -/
theorem divisibleBudgetScaleFactor_row {m : ℕ} {q budget : ℝ}
    (hbudget : 0 < budget) (hq : 0 ≤ q)
    (p z : Fin m → ℝ) (hz : z ∈ divisibleAtMostRow m q) :
    divisibleBudgetScaleFactor budget p z • z ∈ divisibleAtMostRow m q := by
  obtain ⟨hscale0, hscale1⟩ := divisibleBudgetScaleFactor_bounds hbudget p z
  change (∀ g, 0 ≤ (divisibleBudgetScaleFactor budget p z • z) g) ∧
    (∑ g : Fin m, (divisibleBudgetScaleFactor budget p z • z) g) ≤ q
  constructor
  · intro g
    change 0 ≤ divisibleBudgetScaleFactor budget p z * z g
    exact mul_nonneg hscale0 (hz.1 g)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    calc
      divisibleBudgetScaleFactor budget p z * (∑ g : Fin m, z g) ≤
          divisibleBudgetScaleFactor budget p z * q :=
        mul_le_mul_of_nonneg_left hz.2 hscale0
      _ ≤ q := by nlinarith

/-- The radial factor makes a row affordable at any price. -/
theorem divisibleBudgetScaleFactor_affordable {m : ℕ} {q budget : ℝ}
    (hbudget : 0 < budget) (hq : 0 ≤ q)
    (p z : Fin m → ℝ) (hz : z ∈ divisibleAtMostRow m q) :
    divisibleBudgetScaleFactor budget p z • z ∈
      divisibleBudgetRow m q budget p := by
  have hden : 0 < max budget (divisibleBundleCost p z) :=
    lt_of_lt_of_le hbudget (le_max_left _ _)
  have hscale0 := (divisibleBudgetScaleFactor_bounds hbudget p z).1
  constructor
  · exact divisibleBudgetScaleFactor_row hbudget hq p z hz
  · have hle : divisibleBundleCost p z ≤
        max budget (divisibleBundleCost p z) := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hscale0
    have hcancel : divisibleBudgetScaleFactor budget p z *
        max budget (divisibleBundleCost p z) = budget := by
      unfold divisibleBudgetScaleFactor
      exact div_mul_cancel₀ budget hden.ne'
    have hcost : divisibleBundleCost p
        (divisibleBudgetScaleFactor budget p z • z) =
        divisibleBudgetScaleFactor budget p z * divisibleBundleCost p z := by
      simp only [divisibleBundleCost, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    rw [hcost]
    exact hmul.trans_eq hcancel

/-- At an affordable reference price the scaling factor is one. -/
theorem divisibleBudgetScaleFactor_eq_one {m : ℕ} {budget : ℝ}
    (hbudget : 0 < budget) (p z : Fin m → ℝ)
    (hz : divisibleBundleCost p z ≤ budget) :
    divisibleBudgetScaleFactor budget p z = 1 := by
  unfold divisibleBudgetScaleFactor
  rw [max_eq_left hz]
  exact div_self hbudget.ne'

/-- The factor varies continuously with prices for each fixed bundle. -/
theorem divisibleBudgetScaleFactor_continuous {m : ℕ} {budget : ℝ}
    (hbudget : 0 < budget) (z : Fin m → ℝ) :
    Continuous (fun p : Fin m → ℝ => divisibleBudgetScaleFactor budget p z) := by
  have hcost : Continuous (fun p : Fin m → ℝ => divisibleBundleCost p z) := by
    convert divisibleBundleCost_continuous z using 1
    funext p
    simp only [divisibleBundleCost]
    apply Finset.sum_congr rfl
    intro g _
    exact mul_comm _ _
  apply continuous_const.div (continuous_const.max hcost)
  intro p
  exact (lt_of_lt_of_le hbudget (le_max_left _ _)).ne'

end FairDivision.FE
