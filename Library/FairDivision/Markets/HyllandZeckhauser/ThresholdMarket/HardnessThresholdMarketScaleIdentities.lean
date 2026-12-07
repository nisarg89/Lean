import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketCounts

/-!
# Exact rational scale identities for the threshold market

The source local-decoding lemma uses `η = τ (U-L)`. The concrete `a=1/2`
market counts encode this relation through `k` and `r`. These identities
are arithmetic prerequisites only; they do not assert the analytic error
bounds or a sufficiently large `K` for Lemma 4.20.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The high-price encoding interval has width `1/(2k)`. -/
theorem endpointGap_eq (s : ThresholdMarketScale) :
    s.upperEndpoint - s.lowerEndpoint = 1 / (2 * (s.k : ℚ)) := by
  have hk : (s.k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 28032)
      s.k_lower))
  unfold upperEndpoint lowerEndpoint
  field_simp [hk]
  ring

/-- The reference tolerance is exactly the relative tolerance times
the high-price encoding interval. -/
theorem referenceTolerance_eq_relative_times_gap (s : ThresholdMarketScale) :
    s.referenceTolerance =
      s.relativeTolerance * (s.upperEndpoint - s.lowerEndpoint) := by
  rw [s.endpointGap_eq]
  have hk : (s.k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 28032)
      s.k_lower))
  have hr : (s.r : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt s.r_positive)
  unfold referenceTolerance relativeTolerance
  field_simp [hk, hr]
  ring

/-- Both endpoints remain ordered for every allowed scale. -/
theorem endpointGap_pos (s : ThresholdMarketScale) :
    (0 : ℚ) < s.upperEndpoint - s.lowerEndpoint := by
  rw [s.endpointGap_eq]
  have hk : (0 : ℚ) < s.k := by exact_mod_cast
    (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
  positivity

/-- The source tolerance parameter is positive. -/
theorem relativeTolerance_pos (s : ThresholdMarketScale) :
    (0 : ℚ) < s.relativeTolerance := by
  unfold relativeTolerance
  have hr : (0 : ℚ) < s.r := by exact_mod_cast s.r_positive
  positivity

/-- The integer `r≥1` already makes the concrete relative tolerance no
larger than the source paper's preliminary `κ/100` choice for
`κ = 1/200`. The additional `τ≤c_a κ` requirement is separate. -/
theorem relativeTolerance_le_threshold_hundred
    (s : ThresholdMarketScale) :
    s.relativeTolerance ≤ thresholdTolerance / 100 := by
  have hrNat : 1 ≤ s.r := s.r_positive
  have hr : (1 : ℚ) ≤ s.r := by exact_mod_cast hrNat
  unfold relativeTolerance thresholdTolerance
  have hden : (0 : ℚ) < 20000 * s.r := by positivity
  apply (div_le_iff₀ hden).mpr
  norm_num <;> linarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
