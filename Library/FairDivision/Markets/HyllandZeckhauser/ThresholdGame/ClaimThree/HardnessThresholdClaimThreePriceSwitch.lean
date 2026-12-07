import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketDecoderBasic
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketScaleIdentities

/-!
# Price inequalities from the clipped Claim 3 decoder

The two decoder branches imply strict inequalities for the untruncated
high-group price. These are then combined with the Claim 2 quarter- and
half-price comparisons to supply the reduced-slack price gaps. The
remaining base inequalities are explicit numerical parameter obligations.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Above an interior switch, the untruncated coordinate is above it. -/
theorem clipUnit_gt_implies_gt
    (t κ : ℝ) (hκ : 0 ≤ κ)
    (h : κ < clipUnit t) : κ < t := by
  by_contra hn
  have ht : t ≤ κ := le_of_not_gt hn
  have hc : clipUnit t ≤ κ := by
    unfold clipUnit
    exact max_le hκ ((min_le_right 1 t).trans ht)
  exact (not_le_of_gt h) hc

/-- Below an interior switch, the untruncated coordinate is below it. -/
theorem clipUnit_lt_implies_lt
    (t κ : ℝ) (hκ : 0 ≤ κ)
    (h : clipUnit t < 1 - κ) : t < 1 - κ := by
  by_contra hn
  have ht : 1 - κ ≤ t := le_of_not_gt hn
  have hc : 1 - κ ≤ clipUnit t := by
    unfold clipUnit
    exact (le_min (by linarith) ht).trans (le_max_right _ _)
  exact (not_le_of_gt h) hc

/-- Decoding above the switch places the high price above the
corresponding affine threshold. -/
theorem highPrice_gt_of_decode_gt
    (L U P κ : ℝ) (hgap : 0 < U - L) (hκ : 0 ≤ κ)
    (h : κ < clipUnit ((P - L) / (U - L))) :
    L + κ * (U - L) < P := by
  have ht := clipUnit_gt_implies_gt
    ((P - L) / (U - L)) κ hκ h
  have hmul := (lt_div_iff₀ hgap).mp ht
  linarith

/-- Decoding below the switch places the high price below the
corresponding affine threshold. -/
theorem highPrice_lt_of_decode_lt
    (L U P κ : ℝ) (hgap : 0 < U - L) (hκ : 0 ≤ κ)
    (h : clipUnit ((P - L) / (U - L)) < 1 - κ) :
    P < U - κ * (U - L) := by
  have ht := clipUnit_lt_implies_lt
    ((P - L) / (U - L)) κ hκ h
  have hmul := (div_lt_iff₀ hgap).mp ht
  nlinarith

/-- Claim 2 quarter- and half-price comparisons imply the two floor
switch gaps once the corresponding manuscript parameter inequalities
are supplied. -/
theorem floorPriceGaps_of_highSwitch
    (L U P q m r κ δ E₁ E₂ : ℝ)
    (hgap : 0 < U - L) (hκ : 0 ≤ κ)
    (hswitch : κ < clipUnit ((P - L) / (U - L)))
    (hq : |q - P / 4| ≤ E₁)
    (hm : |m - P / 2| ≤ E₂)
    (hbaseQ : δ / 8 ≤ (L + κ * (U - L)) / 4 - E₁ - r / 2)
    (hbaseM : δ / 4 ≤ (L + κ * (U - L)) / 2 - E₂ - r) :
    δ / 8 ≤ q - r / 2 ∧ δ / 4 ≤ m - r := by
  have hP := highPrice_gt_of_decode_gt L U P κ hgap hκ hswitch
  rcases abs_le.mp hq with ⟨hqlo, _⟩
  rcases abs_le.mp hm with ⟨hmlo, _⟩
  constructor <;> linarith

/-- For the opposite decoder branch, a lower bound on an alternative
price becomes a definite half-value price advantage over the high good. -/
theorem alternativePriceGap_of_lowSwitch
    (L U P a κ δ : ℝ)
    (hgap : 0 < U - L) (hκ : 0 ≤ κ)
    (hswitch : clipUnit ((P - L) / (U - L)) < 1 - κ)
    (hbase : (U - κ * (U - L)) / 2 + δ / 4 ≤ a) :
    P / 2 + δ / 4 ≤ a := by
  have hP := highPrice_lt_of_decode_lt L U P κ hgap hκ hswitch
  linarith

/-- Manuscript-scale floor switch with δ = κ(U-L). The Claim 2
quarter/half-price errors and the floor-reference error must each be
small on the much finer κ(U-L) scale. -/
theorem floorPriceGaps_of_switch_with_comparison_errors
    (L U P q m r κ E₁ E₂ E_F : ℝ)
    (hgap : 0 < U - L) (hκ : 0 ≤ κ)
    (hswitch : κ < clipUnit ((P - L) / (U - L)))
    (hq : |q - P / 4| ≤ E₁)
    (hm : |m - P / 2| ≤ E₂)
    (hr : r ≤ L / 2 + E_F)
    (hsmallQ : E₁ + E_F / 2 ≤ κ * (U - L) / 8)
    (hsmallM : E₂ + E_F ≤ κ * (U - L) / 4) :
    κ * (U - L) / 8 ≤ q - r / 2 ∧
      κ * (U - L) / 4 ≤ m - r := by
  apply floorPriceGaps_of_highSwitch
    L U P q m r κ (κ * (U - L)) E₁ E₂
    hgap hκ hswitch hq hm
  · nlinarith [hr, hsmallQ]
  · nlinarith [hr, hsmallM]

/-- The opposite decoder branch makes both middle and upper-reference
groups more expensive than a half-value high option, provided their
Claim 2 lower windows are accurate on the κ(U-L) scale. -/
theorem alternativePriceGaps_of_switch_with_lower_windows
    (L U P m rU κ E_M E_R : ℝ)
    (hgap : 0 < U - L) (hκ : 0 ≤ κ)
    (hswitch : clipUnit ((P - L) / (U - L)) < 1 - κ)
    (hm : U / 2 - E_M ≤ m)
    (hr : U / 2 - E_R ≤ rU)
    (hsmallM : E_M ≤ κ * (U - L) / 4)
    (hsmallR : E_R ≤ κ * (U - L) / 4) :
    P / 2 + κ * (U - L) / 4 ≤ m ∧
      P / 2 + κ * (U - L) / 4 ≤ rU := by
  constructor
  · apply alternativePriceGap_of_lowSwitch
      L U P m κ (κ * (U - L)) hgap hκ hswitch
    nlinarith [hm, hsmallM]
  · apply alternativePriceGap_of_lowSwitch
      L U P rU κ (κ * (U - L)) hgap hκ hswitch
    nlinarith [hr, hsmallR]

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual high-group minimum price is above the affine switch
whenever the concrete decoder is above it. -/
theorem highGroupMinimumPrice_gt_of_decode_gt
    (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℝ) (v : Fin n)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (h : κ < s.decodeThreshold G hG p v) :
    (s.lowerEndpoint : ℝ) +
      κ * ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) <
        s.highGroupMinimumPrice G hG p v := by
  have hgap : (0 : ℝ) <
      (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) := by
    exact_mod_cast s.endpointGap_pos
  change κ < clipUnit
    ((s.highGroupMinimumPrice G hG p v - (s.lowerEndpoint : ℝ)) /
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) at h
  exact highPrice_gt_of_decode_gt
    (s.lowerEndpoint : ℝ) (s.upperEndpoint : ℝ)
    (s.highGroupMinimumPrice G hG p v) κ hgap hκ h

/-- The symmetric actual-market switch inequality. -/
theorem highGroupMinimumPrice_lt_of_decode_lt
    (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℝ) (v : Fin n)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (h : s.decodeThreshold G hG p v < 1 - κ) :
    s.highGroupMinimumPrice G hG p v <
      (s.upperEndpoint : ℝ) -
        κ * ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) := by
  have hgap : (0 : ℝ) <
      (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) := by
    exact_mod_cast s.endpointGap_pos
  change clipUnit
    ((s.highGroupMinimumPrice G hG p v - (s.lowerEndpoint : ℝ)) /
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) < 1 - κ at h
  exact highPrice_lt_of_decode_lt
    (s.lowerEndpoint : ℝ) (s.upperEndpoint : ℝ)
    (s.highGroupMinimumPrice G hG p v) κ hgap hκ h

end ThresholdMarketScale
end FairDivision.FE.Hardness
