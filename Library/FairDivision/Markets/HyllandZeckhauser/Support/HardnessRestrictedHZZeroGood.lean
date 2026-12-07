import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# Zero-valued goods have zero price in a restricted HZ equilibrium

Exact zero expenditure, column clearing, and nonnegative prices force the
price of every globally zero-valued good to vanish. This applies to each
balancing good in the explicit threshold source market and supplies actual
free filler for every buyer. It is a generic consequence of the restricted
HZ relation; no approximate best-response estimate is used.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every globally zero-valued good has zero price in a restricted
approximate HZ equilibrium. -/
theorem restrictedHZ_zeroColumn_price_zero {A : ℕ} (ζ : ℝ)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ζ u x p)
    (g : Fin A) (hzero : ∀ i : Fin A, u i g = 0) : p g = 0 := by
  rcases hHZ with ⟨hx, hp, _, _, _, hno⟩
  have hpoint := (noZeroValueExpenditure_iff_pointwise u x p hx.1 hp).mp hno
  have hsum : (∑ i : Fin A, p g * x i g) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact hpoint i g (hzero i)
  have hmul : p g * (∑ i : Fin A, x i g) = 0 := by
    rw [Finset.mul_sum]
    exact hsum
  simpa only [hx.2.2 g, mul_one] using hmul

end FairDivision.FE.Hardness
