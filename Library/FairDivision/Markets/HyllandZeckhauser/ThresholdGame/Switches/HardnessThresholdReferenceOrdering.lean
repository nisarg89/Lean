import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperReferenceApprovers
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferenceRevenue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferenceWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketScaleIdentities

/-!
# Ordering of the two reference prices in Claim 1

The floor and upper reference populations have nominal price centers `L/2`
and `U/2`. Their small gap is `1/(4k)`, so a fixed bound such as
`epsilon ≤ 1/100` does not prove their ordering. This module keeps the
required scale-dependent small-error condition explicit. Claim 2's wire
revenue and middle-price upper bound do not enter this argument.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Division-free quantitative comparison of the two nominal reference
intervals. The coefficient `25` is deliberately slack: it absorbs the
reference surcharge and both HZ error factors. -/
theorem hzReferencePrices_order_of_nominalBounds
    (L U η ε rF rU : ℝ)
    (hL0 : 0 ≤ L) (hL4 : L ≤ 4)
    (hU0 : 0 ≤ U) (hU4 : U ≤ 4) (hLU : L < U)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsmall : η + 25 * ε < U - L)
    (hfloor : rF ≤ (L + η) / 2 * (1 + ε))
    (hupper : rU ≤ (U + η) / 2 * (1 + ε))
    (hupperLow : U / 2 ≤ rU * (1 + U / 2 * ε)) :
    rF < rU := by
  have hfactor : 0 < 1 + U / 2 * ε := by
    nlinarith [mul_nonneg hU0 hε0]
  have hrU0 : 0 ≤ rU := by
    by_contra hnot
    have hrUlt : rU < 0 := lt_of_not_ge hnot
    have hbad : rU * (1 + U / 2 * ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hrUlt) (le_of_lt hfactor)
    linarith
  have hfloorProd : (L + η) * ε ≤ 5 * ε :=
    mul_le_mul_of_nonneg_right (by linarith : L + η ≤ 5) hε0
  have hfloorCoarse : rF ≤ (L + η) / 2 + (5 / 2) * ε := by
    nlinarith [hfloor, hfloorProd]
  have hupperProd : (U + η) * (1 + ε) ≤ 5 * (1 + ε) :=
    mul_le_mul_of_nonneg_right (by linarith : U + η ≤ 5)
      (by linarith)
  have hrU5 : rU ≤ 5 := by
    nlinarith [hupper, hupperProd]
  have hUrU : (U / 2) * rU ≤ 10 := by
    have haux : 0 ≤ (2 - U / 2) * rU :=
      mul_nonneg (by linarith) hrU0
    nlinarith
  have herror : ((U / 2) * rU) * ε ≤ 10 * ε :=
    mul_le_mul_of_nonneg_right hUrU hε0
  have hupperCoarse : U / 2 ≤ rU + 10 * ε := by
    nlinarith [hupperLow, herror]
  linarith

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The concrete `eta = (U-L)/(20000r)` is at most a tenth of the
reference-center separation. -/
theorem referenceTolerance_le_tenthGap :
    (s.referenceTolerance : ℚ) ≤
      (s.upperEndpoint - s.lowerEndpoint) / 10 := by
  have hτ : s.relativeTolerance ≤ 1 / 10 := by
    have hsmall := s.relativeTolerance_le_threshold_hundred
    unfold thresholdTolerance at hsmall
    linarith
  have hgap := le_of_lt s.endpointGap_pos
  rw [s.referenceTolerance_eq_relative_times_gap]
  nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith :
    0 ≤ 1 / 10 - s.relativeTolerance)) hgap]

/-- The manuscript's inverse-square accuracy is stronger than the
one-hundredth-of-gap condition once the concrete market scale is used.
The source Theorem 4.21 permits decreasing its constant `e_a`; taking
`e_a ≤ 1` gives the premise here from `epsilon ≤ e_a / K²`. -/
theorem inverseSquareError_le_referenceGap
    (ε : ℝ) (hε : ε ≤ 1 / ((s.k : ℝ) * (s.k : ℝ))) :
    ε ≤ ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 100 := by
  have hkNat : 200 ≤ s.k := (by decide : 200 ≤ 28032).trans s.k_lower
  have hk : (200 : ℝ) ≤ (s.k : ℝ) := by exact_mod_cast hkNat
  have hkpos : (0 : ℝ) < (s.k : ℝ) := by linarith
  have hprod : 200 * (s.k : ℝ) ≤ (s.k : ℝ) * (s.k : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith :
      0 ≤ (s.k : ℝ) - 200)) (le_of_lt hkpos)]
  have hdiv : 1 / ((s.k : ℝ) * (s.k : ℝ)) ≤
      1 / (200 * (s.k : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity :
      0 < (s.k : ℝ) * (s.k : ℝ)) (by positivity :
      0 < 200 * (s.k : ℝ))).2
    nlinarith
  have hgap : ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) =
      1 / (2 * (s.k : ℝ)) := by
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) s.endpointGap_eq
    norm_num at hcast ⊢
    exact hcast
  rw [hgap]
  have hk0 : (s.k : ℝ) ≠ 0 := ne_of_gt hkpos
  have heq : (1 / (2 * (s.k : ℝ))) / 100 =
      1 / (200 * (s.k : ℝ)) := by
    field_simp [hk0]
    ring
  rw [heq]
  exact hε.trans hdiv

/-- At a common-price restricted-HZ answer, the upper reference is
strictly dearer than the floor reference whenever the approximation error
is at most one hundredth of the encoded high-price interval. -/
theorem floorReferencePrice_lt_upperReferencePrice
    (hG : G.IsAdmissible) (v : Fin n)
    (ε rF rU : ℝ) (hε0 : 0 ≤ ε)
    (hεgap : ε ≤
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hfloorPrice : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hupperPrice : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU) :
    rF < rU := by
  have hLq := s.floor_lowerEndpoint_window
  have hL0 : (0 : ℝ) ≤ (s.lowerEndpoint : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ s.lowerEndpoint by linarith [hLq.1])
  have hL4 : (s.lowerEndpoint : ℝ) ≤ 4 := by exact_mod_cast hLq.2
  have hU4q : s.upperEndpoint ≤ 4 := by
    unfold upperEndpoint
    have hk : (0 : ℚ) < s.k := by exact_mod_cast
      (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
    have hfrac : (0 : ℚ) ≤ 1 / (4 * s.k) := by positivity
    linarith
  have hU4 : (s.upperEndpoint : ℝ) ≤ 4 := by exact_mod_cast hU4q
  have hgapQ := s.endpointGap_pos
  have hLU : (s.lowerEndpoint : ℝ) < (s.upperEndpoint : ℝ) := by
    exact_mod_cast (show s.lowerEndpoint < s.upperEndpoint by linarith)
  have hU0 : (0 : ℝ) ≤ (s.upperEndpoint : ℝ) := by linarith
  have hηq := s.floor_referenceTolerance_window
  have hη0 : (0 : ℝ) ≤ (s.referenceTolerance : ℝ) := by
    exact_mod_cast hηq.1
  have hη1 : (s.referenceTolerance : ℝ) ≤ 1 := by
    have h := hηq.2
    exact_mod_cast (show s.referenceTolerance ≤ (1 : ℚ) by linarith)
  have hε1 : ε ≤ 1 := by
    have hgap4 : (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) ≤ 4 := by
      linarith
    linarith
  have hηgapQ := s.referenceTolerance_le_tenthGap
  have hηgap : (s.referenceTolerance : ℝ) ≤
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 10 := by
    exact_mod_cast hηgapQ
  have hsmall : (s.referenceTolerance : ℝ) + 25 * ε <
      (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) := by
    nlinarith [hηgap, hεgap, hLU]
  exact hzReferencePrices_order_of_nominalBounds
    (s.lowerEndpoint : ℝ) (s.upperEndpoint : ℝ)
    (s.referenceTolerance : ℝ) ε rF rU
    hL0 hL4 hU0 hU4 hLU hη0 hη1 hε0 hε1 hsmall
    (s.floorReferencePrice_nominalUpper_of_uniform G hG v
      ε rF hε0 x p hHZ hfloorPrice)
    (s.upperReferencePrice_nominalUpper_of_uniform G hG v
      ε rU hε0 x p hHZ hupperPrice)
    (s.upperReferencePrice_nominalLower_of_uniform G hG v
      ε rU (by linarith [hεgap, hU4, hL0]) x p hHZ hupperPrice)

end ThresholdMarketScale
end FairDivision.FE.Hardness
