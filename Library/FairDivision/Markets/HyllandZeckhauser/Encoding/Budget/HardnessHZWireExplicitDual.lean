import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZDemandSlack
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireReferenceBounds

/-!
# Explicit optimum for a two-price HZ wire buyer

When the source low price is below one and the target high price is at least
`7/2`, the mixed low/high benchmark is optimal.  The two tight option rows
give an explicit demand dual with mass multiplier at least `1/4`.  This is
the positive multiplier used in the actual-to-ideal Claim 3 wire estimate.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The budget multiplier of the exact two-option wire demand problem. -/
noncomputable def hzWireBudgetMultiplier (P q : ℝ) : ℝ :=
  1 / (2 * (P - q))

/-- The unit-mass multiplier of the exact two-option wire demand problem. -/
noncomputable def hzWireMassMultiplier (P q : ℝ) : ℝ :=
  (P - 2 * q) / (2 * (P - q))

/-- The manuscript price window makes the wire mass multiplier uniformly
positive.  The key numerical inequality is `3q ≤ P`. -/
theorem hzWireExplicitDual_bounds (P q : ℝ)
    (hP : 7 / 2 ≤ P) (hq0 : 0 ≤ q) (hqhi : q ≤ 11 / 10) :
    0 ≤ hzWireBudgetMultiplier P q ∧
      hzWireBudgetMultiplier P q ≤ 1 ∧
      1 / 4 ≤ hzWireMassMultiplier P q := by
  have hD : 0 < P - q := by linarith
  have hD2 : 0 < 2 * (P - q) := by positivity
  have h3q : 3 * q ≤ P := by linarith
  unfold hzWireBudgetMultiplier hzWireMassMultiplier
  constructor
  · positivity
  constructor
  · apply (div_le_iff₀ hD2).2
    nlinarith
  · apply (le_div_iff₀ hD2).2
    nlinarith

/-- Tight low and high option rows for the explicit dual. -/
theorem hzWireExplicitDual_tight (P q : ℝ) (hPq : q < P) :
    hzWireBudgetMultiplier P q * q +
        hzWireMassMultiplier P q = 1 / 2 ∧
      hzWireBudgetMultiplier P q * P +
        hzWireMassMultiplier P q = 1 := by
  have hD : P - q ≠ 0 := ne_of_gt (sub_pos.mpr hPq)
  unfold hzWireBudgetMultiplier hzWireMassMultiplier
  constructor <;> field_simp [hD] <;> ring

/-- A concrete optimal dual for every wire row with the manuscript's
three-value preferences.  The mixed benchmark certifies attainment. -/
theorem hzWireExplicitDemandDual {A : ℕ}
    (u p : Fin A → ℝ) (L H : Finset (Fin A))
    (gL gH : Fin A) (hgL : gL ∈ L) (hgH : gH ∈ H)
    (hdisj : Disjoint L H)
    (P q : ℝ) (hP : 7 / 2 ≤ P) (hq0 : 0 ≤ q)
    (hqhi : q ≤ 11 / 10) (hq1 : q < 1)
    (hp0 : ∀ g, 0 ≤ p g)
    (hpL : ∀ g ∈ L, p g = q)
    (hpH : ∀ g ∈ H, p g = P)
    (hu : ∀ g, u g =
      if g ∈ L then 1 / 2 else if g ∈ H then 1 else 0) :
    IsHZDemandDualOptimal u p
      (hzWireBudgetMultiplier P q) (hzWireMassMultiplier P q) := by
  classical
  have hneq : gL ≠ gH := by
    intro h
    subst gH
    exact (Finset.disjoint_left.mp hdisj) hgL hgH
  have hgHnotL : gH ∉ L := by
    intro h
    exact (Finset.disjoint_left.mp hdisj) h hgH
  have huL : u gL = 1 / 2 := by simp [hu gL, hgL]
  have huH : u gH = 1 := by simp [hu gH, hgHnotL, hgH]
  obtain ⟨t, ht0, hmix, y, hy, hyvalue⟩ :=
    hzWireLowCheap_budgetBenchmark u p gL gH hneq q P
      hq0 hq1 hP (hpL gL hgL) (hpH gH hgH) huL huH
  obtain ⟨hβ0, hβ1, hμmin⟩ :=
    hzWireExplicitDual_bounds P q hP hq0 hqhi
  obtain ⟨htightL, htightH⟩ :=
    hzWireExplicitDual_tight P q (by linarith)
  refine ⟨hβ0, hβ1, by linarith, ?_, ?_⟩
  · intro g
    rw [hu g]
    by_cases hLg : g ∈ L
    · rw [hpL g hLg]
      simpa [hLg] using (le_of_eq htightL.symm)
    · by_cases hHg : g ∈ H
      · rw [hpH g hHg]
        simpa [hLg, hHg] using (le_of_eq htightH.symm)
      · have hβp : 0 ≤ hzWireBudgetMultiplier P q * p g :=
          mul_nonneg hβ0 (hp0 g)
        simpa [hLg, hHg] using
          (add_nonneg hβp (by linarith : 0 ≤ hzWireMassMultiplier P q))
  · refine ⟨y, hy, ?_⟩
    rw [hyvalue]
    have hD : P - q ≠ 0 := by linarith
    unfold hzWireBudgetMultiplier hzWireMassMultiplier
    field_simp [hD]
    nlinarith [hmix]

end FairDivision.FE.Hardness
