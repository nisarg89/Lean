import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoSwitchScale

/-!
# Routine Claim 3 low/middle price ranges

The sharp Claim 2 error is much smaller than one unit of price.  The
high-group window therefore puts all low and middle group prices in the
coarse ranges needed for the lower-link budget and the switch price cap.
This arithmetic is separated from the demand-dual market arguments.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The source's sharp comparison scale is at most `1/10000` because
its encoded high-price interval has width at most one. -/
theorem comparisonError_le_oneTenThousand_of_gap
    (s : ThresholdMarketScale) (η : ℝ)
    (hη : η ≤
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 10000) :
    η ≤ 1 / 10000 := by
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  have hgap : (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) =
      1 / (2 * (s.k : ℝ)) := by
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) s.endpointGap_eq
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using hcast
  have hden : (0 : ℝ) < 2 * (s.k : ℝ) := by
    nlinarith
  have hgapLe :
      (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) ≤ 1 := by
    rw [hgap]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  linarith

/-- The normalized market's Claim 2 comparisons imply all coarse
price thresholds and a common cap of three for low/middle goods. -/
theorem lowMiddle_coarseBounds_of_sharpClaimTwo
    (s : ThresholdMarketScale) (P q m η : ℝ)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 22 / 5)
    (hη : η ≤
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 10000)
    (hqm : |q - m / 2| ≤ η)
    (hmP : |m - P / 2| ≤ η) :
    3 / 4 ≤ q ∧ 3 / 2 ≤ m ∧ q ≤ 3 ∧ m ≤ 3 := by
  have hηsmall := s.comparisonError_le_oneTenThousand_of_gap η hη
  have hq := abs_le.mp hqm
  have hm := abs_le.mp hmP
  constructor
  · linarith [hq.1, hm.1]
  constructor
  · linarith [hm.1]
  constructor
  · linarith [hq.2, hm.2]
  · linarith [hm.2]

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Pointwise price floors/caps for the actual named good groups. -/
theorem namedPriceCaps_of_sharpClaimTwo
    (hG : G.IsAdmissible) (v : Fin n)
    (P q m rU η : ℝ)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 22 / 5)
    (hη : η ≤
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 10000)
    (hqm : |q - m / 2| ≤ η)
    (hmP : |m - P / 2| ≤ η)
    (hrUCap : rU ≤ 3)
    (p : Fin (s.marketSize G) → ℝ)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hpriceU : ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v),
      p g = rU) :
    (∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      3 / 4 ≤ p g) ∧
    (∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      3 / 2 ≤ p g) ∧
    (∀ g ∈
      s.goodSetFin G hG (s.lowGoodSet G v) ∪
        s.goodSetFin G hG (s.middleGoodSet G v), p g ≤ 3) ∧
    (∀ g ∈
      s.goodSetFin G hG (s.middleGoodSet G v) ∪
        s.goodSetFin G hG (s.upperReferenceGoodSet G v), p g ≤ 3) := by
  have hb := s.lowMiddle_coarseBounds_of_sharpClaimTwo
    P q m η hPlo hPhi hη hqm hmP
  constructor
  · intro g hg
    rw [hpriceL g hg]
    exact hb.1
  constructor
  · intro g hg
    rw [hpriceM g hg]
    exact hb.2.1
  constructor
  · intro g hg
    rcases Finset.mem_union.mp hg with hgL | hgM
    · rw [hpriceL g hgL]
      exact hb.2.2.1
    · rw [hpriceM g hgM]
      exact hb.2.2.2
  · intro g hg
    rcases Finset.mem_union.mp hg with hgM | hgU
    · rw [hpriceM g hgM]
      exact hb.2.2.2
    · rw [hpriceU g hgU]
      exact hrUCap

end ThresholdMarketScale
end FairDivision.FE.Hardness
