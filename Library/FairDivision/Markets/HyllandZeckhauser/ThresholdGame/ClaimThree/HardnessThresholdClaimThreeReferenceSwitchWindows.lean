import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeUpperReferenceWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferenceWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoComparisonBudget

/-!
# Both reference-good windows at the Claim 3 switch scale

The high decoder's comparison tolerance is much larger than the small
`O(ε)` shift of either anchor reference price.  These lemmas convert
the nominal anchor inequalities into the two reference windows used by
the floor and upper-buyer switch proofs.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The comparison tolerance dominates the explicit reference-anchor
errors. -/
theorem comparisonTolerance_referenceSwitchLowerBounds
    (s : ThresholdMarketScale) (ε : ℝ) (hε : 0 ≤ ε) :
    (s.referenceTolerance : ℝ) + 3 * ε ≤
      (s.referenceTolerance : ℝ) + 25000 * (s.k : ℝ) * ε ∧
    5 * ε ≤
      (s.referenceTolerance : ℝ) + 25000 * (s.k : ℝ) * ε := by
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  have hτ : (0 : ℝ) ≤ (s.referenceTolerance : ℝ) := by
    exact_mod_cast (s.floor_referenceTolerance_window).1
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hk) hε]

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Floor-reference price above is no more than the lower endpoint's
half price plus the Claim 2 comparison tolerance. -/
theorem floorReferencePrice_upperSwitchWindow_of_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (ε η rF : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hηlower : (s.referenceTolerance : ℝ) + 3 * ε ≤ η)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈
      s.goodSetFin G hG (s.floorReferenceGoodSet G v),
      p g = rF) :
    rF ≤ (s.lowerEndpoint : ℝ) / 2 + η ∧
      19 / 10 ≤ rF ∧ rF ≤ 21 / 10 := by
  have hnom := s.floorReferencePrice_nominalUpper_of_uniform
    G hG v ε rF hε x p hHZ hpriceF
  have hLq := (s.floor_lowerEndpoint_window).2
  have hτq := s.floor_referenceTolerance_window
  have hL : (s.lowerEndpoint : ℝ) ≤ 4 := by
    exact_mod_cast hLq
  have hτ0 : (0 : ℝ) ≤ (s.referenceTolerance : ℝ) := by
    exact_mod_cast hτq.1
  have hτ1 : (s.referenceTolerance : ℝ) ≤ 1 / 10 := by
    have hcast := (Rat.cast_le (K := ℝ)).2 hτq.2
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
  have hfactor :
      ((s.lowerEndpoint : ℝ) + (s.referenceTolerance : ℝ)) / 2 ≤
        3 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hfactor hε
  have hwindow := s.floorReferencePrice_window_of_uniform
    G hG v ε rF hε hεhi x p hHZ hpriceF
  constructor
  · nlinarith [hnom, hmul, hηlower, hτ0]
  · exact hwindow

/-- The two reference windows with the actual Claim 2 comparison
budget, ready for either decoder branch. -/
theorem referencePrices_switchWindows_of_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (ε rF rU : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈
      s.goodSetFin G hG (s.floorReferenceGoodSet G v),
      p g = rF)
    (hpriceU : ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v),
      p g = rU) :
    let η : ℝ := (s.referenceTolerance : ℝ) +
      25000 * (s.k : ℝ) * ε
    rF ≤ (s.lowerEndpoint : ℝ) / 2 + η ∧
      (s.upperEndpoint : ℝ) / 2 - η ≤ rU ∧
      rU ≤ 3 := by
  dsimp only
  have hη := s.comparisonTolerance_referenceSwitchLowerBounds ε hε
  have hF := s.floorReferencePrice_upperSwitchWindow_of_uniform
    G hG v ε
    ((s.referenceTolerance : ℝ) + 25000 * (s.k : ℝ) * ε)
    rF hε hεhi hη.1 x p hHZ hpriceF
  have hU := s.upperReferencePrice_lowerSwitchWindow_of_uniform
    G hG v ε
    ((s.referenceTolerance : ℝ) + 25000 * (s.k : ℝ) * ε)
    rU hε hεhi hη.2 x p hHZ hpriceU
  exact ⟨hF.1, hU.1, hU.2⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
