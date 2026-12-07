import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoHighPriceCap
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketScaleIdentities

/-!
# Exact quarter-price decoding and strict low-price cap

Once the Claim 2 middle and low comparisons are proved, these identities
finish the encoding. The strict `q<1` conclusion requires an error budget
smaller than the exact `1/(16k)` gap.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The nominal upper high price divided by four is strictly below one
by the exact amount `1/(16k)`. -/
theorem upperEndpoint_quarter_gap (s : ThresholdMarketScale) :
    ((s.upperEndpoint : ℚ) : ℝ) / 4 +
      1 / (16 * (s.k : ℝ)) = 1 := by
  have hk : (s.k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 28032)
      s.k_lower))
  have hq : s.upperEndpoint / 4 + 1 / (16 * (s.k : ℚ)) = 1 := by
    unfold upperEndpoint
    field_simp [hk]
    ring
  have hcast := congrArg (fun a : ℚ => (a : ℝ)) hq
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_mul,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using hcast

/-- At the manuscript's rational scale, the reference tolerance
uses at most `1/(40000k)` of the strict low-price gap budget. -/
theorem referenceTolerance_le_inverseScale
    (s : ThresholdMarketScale) :
    ((s.referenceTolerance : ℚ) : ℝ) ≤
      1 / (40000 * (s.k : ℝ)) := by
  have hk : (0 : ℚ) < s.k := by exact_mod_cast
    (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
  have hrNat : 1 ≤ s.r := s.r_positive
  have hr : (1 : ℚ) ≤ s.r := by exact_mod_cast hrNat
  have hr0 : (0 : ℚ) < s.r := by linarith
  have hden₁ : (0 : ℚ) < 40000 * (s.k : ℚ) * (s.r : ℚ) := by positivity
  have hden₂ : (0 : ℚ) < 40000 * (s.k : ℚ) := by positivity
  have hq : s.referenceTolerance ≤
      1 / (40000 * (s.k : ℚ)) := by
    unfold referenceTolerance
    apply (div_le_div_iff₀ hden₁ hden₂).2
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ 40000 * (s.k : ℚ) by positivity)
      (sub_nonneg.mpr hr)]
  have hcast := (Rat.cast_le (K := ℝ)).2 hq
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_natCast] using hcast

/-- Exact Claim 2 low-price decoder, conditional only on the three
substantive price comparisons and their explicit aggregate error budget. -/
theorem lowPrice_lt_one_of_claimTwo_comparisons
    (s : ThresholdMarketScale)
    (q m P E_P E₁ E₂ : ℝ)
    (hP : P ≤ ((s.upperEndpoint : ℚ) : ℝ) +
      2 * ((s.referenceTolerance : ℚ) : ℝ) + E_P)
    (hqm : |q - m / 2| ≤ E₁)
    (hmP : |m - P / 2| ≤ E₂)
    (hbudget :
      (2 * ((s.referenceTolerance : ℚ) : ℝ) + E_P) / 4 +
        E₁ + E₂ / 2 < 1 / (16 * (s.k : ℝ))) :
    q < 1 := by
  exact hzClaimTwo_lowPrice_lt_one_of_error_budget
    q m P (s.upperEndpoint : ℝ) (s.referenceTolerance : ℝ)
    E_P E₁ E₂ (1 / (16 * (s.k : ℝ)))
    s.upperEndpoint_quarter_gap hP hqm hmP hbudget

/-- A concrete common error target, `1/(100k)` for each price
comparison, is enough to force `q<1` at the manuscript scale. Its
hypotheses remain open until the middle/low revenue contradictions are
proved. -/
theorem lowPrice_lt_one_of_small_comparison_errors
    (s : ThresholdMarketScale)
    (q m P E_P E₁ E₂ : ℝ)
    (hP : P ≤ ((s.upperEndpoint : ℚ) : ℝ) +
      2 * ((s.referenceTolerance : ℚ) : ℝ) + E_P)
    (hqm : |q - m / 2| ≤ E₁)
    (hmP : |m - P / 2| ≤ E₂)
    (hEP : E_P ≤ 1 / (100 * (s.k : ℝ)))
    (hE₁ : E₁ ≤ 1 / (100 * (s.k : ℝ)))
    (hE₂ : E₂ ≤ 1 / (100 * (s.k : ℝ))) :
    q < 1 := by
  have hk : (0 : ℝ) < s.k := by exact_mod_cast
    (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
  let δ : ℝ := 1 / (s.k : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hη := s.referenceTolerance_le_inverseScale
  have hη' : ((s.referenceTolerance : ℚ) : ℝ) ≤ δ / 40000 := by
    dsimp [δ]
    convert hη using 1 <;> field_simp [ne_of_gt hk] <;> ring
  have hEP' : E_P ≤ δ / 100 := by
    dsimp only [δ]
    convert hEP using 1 <;> field_simp [ne_of_gt hk] <;> ring
  have hE₁' : E₁ ≤ δ / 100 := by
    dsimp only [δ]
    convert hE₁ using 1 <;> field_simp [ne_of_gt hk] <;> ring
  have hE₂' : E₂ ≤ δ / 100 := by
    dsimp only [δ]
    convert hE₂ using 1 <;> field_simp [ne_of_gt hk] <;> ring
  have hbudget := hzClaimTwo_explicit_quarterGap_budget
    δ (s.referenceTolerance : ℝ) E_P E₁ E₂
    hδ hη' hEP' hE₁' hE₂'
  have hδsixteen : δ / 16 = 1 / (16 * (s.k : ℝ)) := by
    dsimp [δ]
    field_simp [ne_of_gt hk] <;> ring
  rw [hδsixteen] at hbudget
  exact s.lowPrice_lt_one_of_claimTwo_comparisons
    q m P E_P E₁ E₂ hP hqm hmP hbudget

/-- The low-group price differs from one quarter of the high-group price
by the sum of precisely the two intermediate comparison errors. -/
theorem lowPrice_quarterHigh_error_of_claimTwo_comparisons
    (q m P E₁ E₂ : ℝ)
    (hqm : |q - m / 2| ≤ E₁)
    (hmP : |m - P / 2| ≤ E₂) :
    |q - P / 4| ≤ E₁ + E₂ / 2 :=
  hzClaimTwo_quarterPrice_error q m P E₁ E₂ hqm hmP

end ThresholdMarketScale
end FairDivision.FE.Hardness
