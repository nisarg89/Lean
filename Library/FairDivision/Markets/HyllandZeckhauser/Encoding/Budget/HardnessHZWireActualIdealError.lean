import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireExplicitDual
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZSlackPurchases

/-!
# Actual versus ideal HZ wire payment in Claim 3

The exact mixed benchmark and the approximate HZ row equations determine the
high-good mass to within `O(ε)`.  The explicit two-option dual gives the
needed positive mass multiplier, so free zero-value filler has mass at most
`8ε`.  This file isolates the numerical step before transporting it to the
named threshold-market wire populations.  All constants are explicit.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The wire buyer's actual high mass lies close to the exact mixed
low/high benchmark.  `Z` is the total mass of zero-value goods. -/
theorem hzWireHighMass_twoSided
    (ε P q H L Z t : ℝ)
    (hZ : 0 ≤ Z)
    (hmass : H + L + Z = 1)
    (hbudget : P * H + q * L ≤ 1 + ε)
    (hmix : (P - q) * t = 1 - q)
    (hbest : (1 + t) / 2 ≤ H + L / 2 + ε) :
    t - H ≤ 2 * ε ∧
      (P - q) * (H - t) ≤ ε + q * Z := by
  constructor
  · nlinarith [hmass, hbest]
  · have hmassq : q * (H + L + Z) = q := by rw [hmass, mul_one]
    nlinarith only [hmassq, hbudget, hmix]

/-- The explicit demand dual's `μ ≥ 1/4` turns its `2ε` reduced-slack
bound on free zero-value mass into a concrete `8ε` mass bound. -/
theorem hzWireZeroMass_le_eightError
    (ε μ Z : ℝ) (hμ : 1 / 4 ≤ μ) (hZ : 0 ≤ Z)
    (hslack : μ * Z ≤ 2 * ε) :
    Z ≤ 8 * ε := by
  have hmul := mul_le_mul_of_nonneg_right hμ hZ
  nlinarith [hmul, hslack]

/-- A positive optimal mass multiplier controls the mass assigned to
zero-value goods in an actual restricted HZ row.  The explicit wire dual
above supplies `μ ≥ 1/4` under the manuscript price window. -/
theorem hzWireZeroValueMass_le_eightError {A : ℕ}
    (ε : ℝ) (hε : 0 ≤ ε)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (β μ : ℝ)
    (hdual : IsHZDemandDualOptimal (u i) p β μ)
    (hμ : 1 / 4 ≤ μ)
    (S : Finset (Fin A)) (hzero : ∀ g ∈ S, u i g = 0) :
    bundleMass x S i ≤ 8 * ε := by
  have hslack : ∀ g ∈ S, μ ≤ β * p g + μ - u i g := by
    intro g hg
    rw [hzero g hg]
    have hprod := mul_nonneg hdual.1 (hHZ.2.1 g)
    linarith
  have hσ := hzSelectedMass_mul_slack_le_twoError
    ε μ hε u x p hHZ i β μ hdual S hslack
  have hmass0 : 0 ≤ bundleMass x S i := by
    unfold bundleMass
    apply Finset.sum_nonneg
    intro g _
    exact hHZ.1.1 i g
  exact hzWireZeroMass_le_eightError ε μ (bundleMass x S i)
    hμ hmass0 hσ

/-- Under the compact Claim 1/2 price window, one actual wire buyer's high
payment differs from the mixed optimum at those same actual prices by at
most `25ε`.  The upper price cap is still an explicit upstream premise. -/
theorem hzWireHighPayment_actual_le_twentyFiveError
    (ε P q H L Z t : ℝ)
    (hε : 0 ≤ ε)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 5)
    (hq0 : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hZ0 : 0 ≤ Z) (hZerr : Z ≤ 8 * ε)
    (hmass : H + L + Z = 1)
    (hbudget : P * H + q * L ≤ 1 + ε)
    (hmix : (P - q) * t = 1 - q)
    (hbest : (1 + t) / 2 ≤ H + L / 2 + ε) :
    |P * H - P * t| ≤ 25 * ε := by
  obtain ⟨hbelow, haboveScaled⟩ :=
    hzWireHighMass_twoSided ε P q H L Z t
      hZ0 hmass hbudget hmix hbest
  have hD : 12 / 5 ≤ P - q := by linarith
  have hqZ1 : q * Z ≤ (11 / 10 : ℝ) * Z :=
    mul_le_mul_of_nonneg_right hqhi hZ0
  have hqZ2 : (11 / 10 : ℝ) * Z ≤ (11 / 10) * (8 * ε) :=
    mul_le_mul_of_nonneg_left hZerr (by norm_num)
  have habove : H - t ≤ 5 * ε := by
    by_cases hHt : 0 ≤ H - t
    · have hDmul := mul_le_mul_of_nonneg_right hD hHt
      nlinarith [hDmul, haboveScaled, hqZ1, hqZ2]
    · linarith
  have hAbs : |H - t| ≤ 5 * ε :=
    abs_le.mpr ⟨by linarith, habove⟩
  calc
    |P * H - P * t| = P * |H - t| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ P)]
    _ ≤ P * (5 * ε) :=
      mul_le_mul_of_nonneg_left hAbs (by linarith)
    _ ≤ 25 * ε := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hPhi) hε]

/-- The exact rational-function identity for replacing the actual low
price `q` by the encoded quarter-price `q₀ = p_source/4`. -/
theorem hzWireIdealHighPayment_priceDifference
    (P q q₀ : ℝ)
    (hD : P - q ≠ 0) (hD₀ : P - q₀ ≠ 0) :
    P * (1 - q) / (P - q) - P * (1 - q₀) / (P - q₀) =
      P * (P - 1) * (q₀ - q) / ((P - q) * (P - q₀)) := by
  field_simp [hD, hD₀]
  ring

/-- A fixed price window makes the quarter-price replacement Lipschitz.
The bound is independent of the wire multiplicity; summing over `K`
buyers yields the manuscript's `O(K²ε)` term once `|q-q₀|=O(Kε)` is
inserted. -/
theorem hzWireIdealHighPayment_priceError
    (P q q₀ E : ℝ)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 5)
    (hqlo : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hq₀lo : 0 ≤ q₀) (hq₀hi : q₀ ≤ 11 / 10)
    (hE : 0 ≤ E) (hdiff : |q - q₀| ≤ E) :
    |P * (1 - q) / (P - q) -
      P * (1 - q₀) / (P - q₀)| ≤ 4 * E := by
  have hD : 12 / 5 ≤ P - q := by linarith
  have hD₀ : 12 / 5 ≤ P - q₀ := by linarith
  have hDpos : 0 < P - q := by linarith
  have hD₀pos : 0 < P - q₀ := by linarith
  have hprod : 0 < (P - q) * (P - q₀) := mul_pos hDpos hD₀pos
  have hnum0 : 0 ≤ P * (P - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hnum20 : P * (P - 1) ≤ 20 := by
    have h := mul_le_mul_of_nonneg_left
      (show P - 1 ≤ 4 by linarith) (by linarith : 0 ≤ P)
    nlinarith
  have hdenLo : (12 / 5 : ℝ) * (12 / 5) ≤
      (P - q) * (P - q₀) := by
    have hleft := mul_le_mul_of_nonneg_left hD₀
      (by norm_num : 0 ≤ (12 / 5 : ℝ))
    have hright := mul_le_mul_of_nonneg_right hD
      (le_of_lt hD₀pos)
    nlinarith [hleft, hright]
  have hcoeff : P * (P - 1) ≤ 4 * ((P - q) * (P - q₀)) := by
    nlinarith [hnum20, hdenLo]
  calc
    |P * (1 - q) / (P - q) -
        P * (1 - q₀) / (P - q₀)| =
        (P * (P - 1)) * |q₀ - q| / ((P - q) * (P - q₀)) := by
          rw [hzWireIdealHighPayment_priceDifference P q q₀
            (ne_of_gt hDpos) (ne_of_gt hD₀pos)]
          rw [abs_div, abs_mul, abs_of_nonneg hnum0, abs_of_pos hprod]
    _ ≤ (P * (P - 1)) * E / ((P - q) * (P - q₀)) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hprod)
      exact mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hdiff) hnum0
    _ ≤ 4 * E := by
      apply (div_le_iff₀ hprod).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) hE]

end FairDivision.FE.Hardness
