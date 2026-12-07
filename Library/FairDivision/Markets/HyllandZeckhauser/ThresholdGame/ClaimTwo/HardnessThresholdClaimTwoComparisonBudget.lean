import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoQuarterPrice
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoParameterWindow

/-!
# Separate Claim 2 comparison tolerance

The Claim 1/2 high-price window has error `η_window = η_ref+677kε`.
The named middle-payment cap in the reverse Claim 2 direction contains
`100 * upperPopulation * ε`, potentially as large as `800kε`.
Consequently that cap alone cannot establish both absolute comparisons
with `η_window`.  We reserve the larger comparison budget
`η_cmp = η_ref+25000kε` and prove it still fits within one ten-thousandth
of the endpoint gap, using the manuscript's freely shrinkable accuracy
constant `e_a≤10⁻⁷`.  Deriving the absolute market comparisons within
this budget is a separate clearing/dual obligation.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The enlarged comparison tolerance remains on the switch scale. -/
theorem comparisonTolerance_le_gap_div_tenThousand
    (s : ThresholdMarketScale) (e ε : ℝ)
    (he : e ≤ 1 / 10000000) (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2) :
    ((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε ≤
      (((s.upperEndpoint : ℚ) : ℝ) -
        ((s.lowerEndpoint : ℚ) : ℝ)) / 10000 := by
  have hk : (0 : ℝ) < (s.k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
  have hden : (0 : ℝ) < (12 * (s.k : ℝ)) ^ 2 := by positivity
  have hεden : ε * (12 * (s.k : ℝ)) ^ 2 ≤ e :=
    (le_div_iff₀ hden).mp haccuracy
  have hreference := s.referenceTolerance_le_inverseScale
  have hreferenceMul :
      ((s.referenceTolerance : ℚ) : ℝ) * (40000 * (s.k : ℝ)) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity :
      (0 : ℝ) < 40000 * (s.k : ℝ))).mp hreference
    nlinarith [h]
  have herrorMul :
      (25000 * (s.k : ℝ) * ε) * (40000 * (s.k : ℝ)) ≤ 1 := by
    nlinarith [hεden, he]
  have hcombined :
      ((s.referenceTolerance : ℝ) + 25000 * (s.k : ℝ) * ε) ≤
        1 / (20000 * (s.k : ℝ)) := by
    apply (le_div_iff₀ (by positivity :
      (0 : ℝ) < 20000 * (s.k : ℝ))).mpr
    nlinarith [hreferenceMul, herrorMul]
  have hgap : ((s.upperEndpoint : ℚ) : ℝ) -
      ((s.lowerEndpoint : ℚ) : ℝ) = 1 / (2 * (s.k : ℝ)) := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun r : ℚ => (r : ℝ)) s.endpointGap_eq
  rw [hgap]
  convert hcombined using 1 <;> field_simp [ne_of_gt hk] <;> ring

/-- The comparison budget is nonnegative, independently of market data. -/
theorem comparisonTolerance_nonneg
    (s : ThresholdMarketScale) (ε : ℝ) (hε : 0 ≤ ε) :
    0 ≤ ((s.referenceTolerance : ℚ) : ℝ) +
      25000 * (s.k : ℝ) * ε := by
  have hηq := (s.floor_referenceTolerance_window).1
  have hη : (0 : ℝ) ≤ ((s.referenceTolerance : ℚ) : ℝ) := by
    exact_mod_cast hηq
  have hk : (0 : ℝ) ≤ (s.k : ℝ) := by exact_mod_cast Nat.zero_le s.k
  nlinarith

/-- The Claim 1 high-price tolerance is no larger than the separate
Claim 2 comparison tolerance. -/
theorem effectiveWindowTolerance_le_comparisonTolerance
    (s : ThresholdMarketScale) (ε : ℝ) (hε : 0 ≤ ε) :
    ((s.referenceTolerance : ℚ) : ℝ) + 677 * (s.k : ℝ) * ε ≤
      ((s.referenceTolerance : ℚ) : ℝ) + 25000 * (s.k : ℝ) * ε := by
  have hk : (0 : ℝ) ≤ (s.k : ℝ) := by exact_mod_cast Nat.zero_le s.k
  nlinarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
