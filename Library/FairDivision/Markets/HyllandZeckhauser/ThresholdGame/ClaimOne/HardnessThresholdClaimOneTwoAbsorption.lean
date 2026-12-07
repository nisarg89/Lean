import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneTwoHighWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdEffectiveWindowSmallness

/-!
# Parameter absorption for the actual Claim 1/2 price window

The actual high price lies in a common effective interval only after the
reference tolerance and approximation error are combined. This module
applies the manuscript's adjustable quadratic accuracy parameter to that
same effective interval. The incoming-wire price and market-role facts that
produce the interval are in `HardnessThresholdClaimOneTwoHighWindow`.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The effective high-price interval has relative width at most 1/10000,
and the enlarged absolute interval has width at most 1/50000, when the
manuscript's freely chosen fixed accuracy constant is at most one millionth.
The last two bounds are the concrete high-price cutoffs used by the wire
and Claim 3 calculations. -/
theorem effectiveHighPrice_window_and_smallness_of_source_accuracy
    (s : ThresholdMarketScale) (e ε P : ℝ)
    (hε : 0 ≤ ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (he : e ≤ 1 / 1000000)
    (hwindow :
      ((s.lowerEndpoint : ℚ) : ℝ) -
          (((s.referenceTolerance : ℚ) : ℝ) +
            677 * (s.k : ℝ) * ε) ≤ P ∧
        P ≤ ((s.upperEndpoint : ℚ) : ℝ) +
          (((s.referenceTolerance : ℚ) : ℝ) +
            677 * (s.k : ℝ) * ε)) :
    (((s.referenceTolerance : ℚ) : ℝ) +
        677 * (s.k : ℝ) * ε) /
        (((s.upperEndpoint : ℚ) : ℝ) -
          ((s.lowerEndpoint : ℚ) : ℝ)) ≤ 1 / 10000 ∧
      (((s.upperEndpoint : ℚ) : ℝ) -
          ((s.lowerEndpoint : ℚ) : ℝ)) +
        2 * (((s.referenceTolerance : ℚ) : ℝ) +
          677 * (s.k : ℝ) * ε) ≤ 1 / 50000 ∧
      (7 / 2 : ℝ) ≤ P ∧ P ≤ 22 / 5 := by
  have hsmall := s.scale_effectiveWindow_small_of_source_accuracy
    e ε hε haccuracy he
  have hLq := s.floor_lowerEndpoint_window
  have hL : (39 / 10 : ℝ) ≤ (s.lowerEndpoint : ℝ) := by
    have h : (((39 / 10 : ℚ) : ℝ)) ≤ (s.lowerEndpoint : ℝ) :=
      Rat.cast_le.2 hLq.1
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have hUq : s.upperEndpoint ≤ 4 := by
    unfold upperEndpoint
    have hk : (0 : ℚ) < (s.k : ℚ) := by
      exact_mod_cast (lt_of_lt_of_le
        (by decide : 0 < 28032) s.k_lower)
    have hfrac : (0 : ℚ) ≤ 1 / (4 * (s.k : ℚ)) := by positivity
    linarith
  have hU : (s.upperEndpoint : ℝ) ≤ 4 := by exact_mod_cast hUq
  have hgapq := s.endpointGap_pos
  have hgap : (0 : ℝ) <
      ((s.upperEndpoint : ℚ) : ℝ) -
        ((s.lowerEndpoint : ℚ) : ℝ) := by
    exact_mod_cast hgapq
  obtain ⟨hcutlo, hcuthi⟩ :=
    effectiveWindow_wireCutoffs_of_smallWidth
      (s.lowerEndpoint : ℝ) (s.upperEndpoint : ℝ)
      ((s.referenceTolerance : ℝ) + 677 * (s.k : ℝ) * ε)
      hL hU hgap hsmall.2
  exact ⟨hsmall.1, hsmall.2,
    hcutlo.trans hwindow.1, hwindow.2.trans hcuthi⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
