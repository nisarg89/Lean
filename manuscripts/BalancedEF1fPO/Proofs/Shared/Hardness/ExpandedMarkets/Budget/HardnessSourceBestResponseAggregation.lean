import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# Averaging the source budget test over original-agent copies

The expanded dual tests each original copy separately. Once its own
bundle utility is compared with the retained source projection,
finite averaging gives the source approximate best-response property.
The market-specific own-bundle comparison is proved separately.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A general finite-copy averaging step for the restricted-HZ utility
clause. It makes the exact three losses in the manuscript visible:
the dual budget error, universally desirable goods, and row correction. -/
theorem sourceBestResponse_of_copyBounds {n k : ℕ}
    (u Y Z : Fin n → Fin n → ℝ)
    (q : Fin n → ℝ)
    (U : Fin n → Fin k → ℝ)
    (ρ θ e L ζ : ℝ) (hk : 0 < k)
    (hcopy : ∀ i a y,
      IsHZBudgetBundle q y →
        (∑ g : Fin n, y g * u i g) ≤ U i a + 5 * ρ)
    (haverage : ∀ i,
      (∑ a : Fin k, U i a) / k ≤
        (∑ g : Fin n, u i g * Y i g) + θ + e)
    (hloss : ∀ i,
      (∑ g : Fin n, u i g * Y i g) ≤
        (∑ g : Fin n, u i g * Z i g) + L)
    (herror : 5 * ρ + θ + e + L ≤ ζ) :
    IsHZApproxBestResponse ζ u Z q := by
  intro i y hy
  have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum :
      (k : ℝ) * (∑ g : Fin n, y g * u i g) ≤
        (∑ a : Fin k, U i a) + (k : ℝ) * (5 * ρ) := by
    calc
      _ = ∑ _a : Fin k, (∑ g : Fin n, y g * u i g) := by simp
      _ ≤ ∑ a : Fin k, (U i a + 5 * ρ) := by
        apply Finset.sum_le_sum
        intro a _
        exact hcopy i a y hy
      _ = _ := by simp [Finset.sum_add_distrib]
  have hcopyAvg :
      (∑ g : Fin n, y g * u i g) ≤
        (∑ a : Fin k, U i a) / k + 5 * ρ := by
    have hdiv :
        (∑ g : Fin n, y g * u i g) - 5 * ρ ≤
          (∑ a : Fin k, U i a) / k :=
      (le_div_iff₀ hkreal).2 (by nlinarith [hsum])
    linarith
  have havg := haverage i
  have hlose := hloss i
  change (∑ g : Fin n, y g * u i g) ≤
    crossValue u Z i i + ζ
  unfold crossValue
  have hrewrite :
      (∑ g : Fin n, Z i g * u i g) =
        ∑ g : Fin n, u i g * Z i g := by
    apply Finset.sum_congr rfl
    intro g _
    ring
  rw [hrewrite]
  linarith

end FairDivision.FE.Hardness
