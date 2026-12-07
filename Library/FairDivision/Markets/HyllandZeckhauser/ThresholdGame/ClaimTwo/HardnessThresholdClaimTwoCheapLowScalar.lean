import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoLowerMixed
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleMargin

/-!
# Quantitative aggregate estimate for the cheap-low branch of Claim 2

The manuscript's mixed lower-link demand gives a row inequality involving
the low/middle gap Δ. Summing that inequality over at most 257 lower links
and using the chosen accuracy hierarchy makes their aggregate middle
expenditure at most one. This module isolates the finite arithmetic from
the still separate market-specific mixed-dual construction.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A uniform rowwise mixed-demand estimate over at most 257 buyers
forces their total middle payment below one. The generous `9000ε≤Δ`
condition is implied by the named `η_cmp` gap and `k≥28032`. -/
theorem hzClaimTwo_cheapLow_lowerMiddlePayment_le_one
    {A : ℕ} (I : Finset (Fin A))
    (ε δ Δ : ℝ) (M : Fin A → ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hΔ : 0 < Δ)
    (hC : I.card ≤ 257)
    (hδhi : δ ≤ 1 / 1000)
    (hεhi : ε ≤ 1 / 1000000)
    (hgap : 9000 * ε ≤ Δ)
    (hrow : ∀ i ∈ I,
      Δ * M i ≤ 2 * Δ * (δ + 60 * ε) + (66 / 5) * ε) :
    (∑ i ∈ I, M i) ≤ 1 := by
  classical
  let C : ℝ := (I.card : ℝ)
  have hCR : C ≤ 257 := by
    dsimp only [C]
    exact_mod_cast hC
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hbase0 : 0 ≤ δ + 60 * ε := by linarith
  have hCbase := mul_le_mul_of_nonneg_right hCR hbase0
  have hCeps := mul_le_mul_of_nonneg_right hCR hε
  have hcoef : 2 * C * (δ + 60 * ε) ≤ 3 / 5 := by
    nlinarith [hCbase, hδhi, hεhi]
  have hother : (66 / 5) * C * ε ≤ (2 / 5) * Δ := by
    nlinarith [hCeps, hgap]
  have hsum :
      Δ * (∑ i ∈ I, M i) ≤
        C * (2 * Δ * (δ + 60 * ε) + (66 / 5) * ε) := by
    calc
      Δ * (∑ i ∈ I, M i) = ∑ i ∈ I, Δ * M i := by
        rw [Finset.mul_sum]
      _ ≤ ∑ _i ∈ I,
          (2 * Δ * (δ + 60 * ε) + (66 / 5) * ε) := by
            apply Finset.sum_le_sum
            intro i hi
            exact hrow i hi
      _ = C * (2 * Δ * (δ + 60 * ε) + (66 / 5) * ε) := by
        simp only [C, Finset.sum_const, nsmul_eq_mul]
  have hcoefScaled := mul_le_mul_of_nonneg_right hcoef (le_of_lt hΔ)
  by_contra hnot
  have hgt : 1 < ∑ i ∈ I, M i := lt_of_not_ge hnot
  have hpositive : Δ < Δ * (∑ i ∈ I, M i) := by
    nlinarith [mul_pos hΔ (sub_pos.mpr hgt)]
  nlinarith [hsum, hcoefScaled, hother]

/-- The mixed-demand row inequality only needs a cover of the row by
low, middle, and residual mass. Exact disjointness is unnecessary for this
upper bound. -/
theorem hzLowerMiddlePayment_quantitative_cover
    (ε q m L M Z δ Δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hΔ : 0 < Δ)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (hq : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hqlower : 1 - δ - 59 * ε ≤ q)
    (hgap : q ≤ m / 2)
    (hcover : 1 ≤ L + M + Z)
    (hbudget : q * L + m * M ≤ 1 + ε)
    (hzero : Δ * Z ≤ 6 * ε) :
    Δ * (m * M) ≤
      2 * Δ * (δ + 60 * ε) + (66 / 5) * ε := by
  have hD : m ≤ 2 * (m - q) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hD hM
  have hqcover := mul_nonneg hq (sub_nonneg.mpr hcover)
  have hraw : m * M ≤ 2 * (1 - q + ε + q * Z) := by
    nlinarith [hmul, hqcover, hbudget]
  have hqZ := mul_le_mul_of_nonneg_right hqhi hZ
  have hδbound : 1 - q + ε ≤ δ + 60 * ε := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hraw (le_of_lt hΔ)
  have hqZscaled := mul_le_mul_of_nonneg_left hqZ (le_of_lt hΔ)
  have hzeroScaled := mul_le_mul_of_nonneg_left hzero
    (by norm_num : (0 : ℝ) ≤ 11 / 5)
  nlinarith [hscaled, hqZscaled, hzeroScaled, hδbound]

end FairDivision.FE.Hardness
