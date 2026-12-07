import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdActualIdealWireMarket
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdActualRevenueError
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdIdealResidualFromMarketWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdActualWindowResidual

/-!
# Actual restricted-HZ target residual from the exact ideal account

This module composes the literal target-good revenue error, the exact ideal
incident-wire cancellation, and the actual-to-ideal wire-payment error.
The price-comparison and wire-row error budgets remain explicit: they are
the quantitative Claim 2 and Claim 3 market estimates, not identities.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The target account of the actual market is close to the clipped
incoming-neighbor residual. The ideal account and its price-window bound
are derived from the market, leaving only the low/middle price-comparison
errors and the actual-to-ideal wire-payment error as inputs. -/
theorem targetResidual_actualIdealMarket_bound
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε q m P E₁ E₂ wireError : ℝ)
    (he : e ≤ 1 / 1000000) (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
      p g = P)
    (hP : P = s.highGroupMinimumPrice G hG p v)
    (hE₁ : |q - P / 4| ≤ E₁)
    (hE₂ : |m - P / 2| ≤ E₂)
    (hwire :
      |s.targetWirePaymentFin G hG v x p -
        ((∑ w ∈ G.outNeighbors v,
            ((s.wireMultiplicity : ℝ) -
              ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
                (s.highGroupMinimumPrice G hG p v)
                (s.highGroupMinimumPrice G hG p w))) +
          (∑ u ∈ G.inNeighbors v,
            ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
              (s.highGroupMinimumPrice G hG p u)
              (s.highGroupMinimumPrice G hG p v)))| ≤ wireError) :
    |(s.targetRevenueFin G hG v p -
        (s.lowerLinks (G.inNeighbors v).card : ℝ) -
        (s.upperBuyers (G.outNeighbors v).card : ℝ) -
        s.targetWirePaymentFin G hG v x p) / 2 -
      ((∑ u ∈ G.inNeighbors v,
        s.decodeThreshold G hG p u) - 1 / 2)| ≤
      (((s.lowGoods (G.outNeighbors v).card : ℝ) * E₁ +
        (s.middleGoods (G.outNeighbors v).card : ℝ) * E₂) +
        wireError) / 2 + 1 / 4000 := by
  classical
  let highPrice : Fin n → ℝ := s.highGroupMinimumPrice G hG p
  let Rideal : ℝ :=
    (4 * (s.k : ℝ) * ((G.outNeighbors v).card : ℝ)) * highPrice v
  let Wideal : ℝ :=
    (∑ w ∈ G.outNeighbors v,
      ((s.wireMultiplicity : ℝ) -
        ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
          (highPrice v) (highPrice w))) +
    (∑ u ∈ G.inNeighbors v,
      ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
        (highPrice u) (highPrice v))
  let b : ℝ := s.lowerLinks (G.inNeighbors v).card
  let c : ℝ := s.upperBuyers (G.outNeighbors v).card
  have hprice (u : Fin n) :
      7 / 2 ≤ highPrice u ∧ highPrice u ≤ 22 / 5 := by
    exact (s.highGroupMinimumPrice_smallWindow_of_restrictedHZ
      G hG u e ε he hε haccuracy x p hHZ).2.2
  have hAccount := s.idealTargetAccount_marketIdentity
    G hG v highPrice hprice
  have hresidual :
      Rideal - b - c - Wideal =
        2 * (∑ u ∈ G.inNeighbors v,
          (s.highGroupMinimumPrice G hG p u -
            (s.lowerEndpoint : ℝ)) /
            ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) - 1 -
        ((∑ u ∈ G.inNeighbors v,
            ThresholdMarketScale.idealWireHighError
              ((s.highGroupMinimumPrice G hG p u -
                  (s.lowerEndpoint : ℝ)) /
                ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))
              (s.highGroupMinimumPrice G hG p u)
              (s.highGroupMinimumPrice G hG p v)) -
          (∑ w ∈ G.outNeighbors v,
            ThresholdMarketScale.idealWireHighError
              ((s.highGroupMinimumPrice G hG p v -
                  (s.lowerEndpoint : ℝ)) /
                ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))
              (s.highGroupMinimumPrice G hG p v)
              (s.highGroupMinimumPrice G hG p w))) := by
    simpa only [Rideal, b, c, Wideal, highPrice] using hAccount
  have hIdeal := s.idealResidual_small_of_restrictedHZ_marketWindow
    G hG v e ε (Rideal - b - c - Wideal)
    he hε haccuracy x p hHZ hresidual
  have hRraw := s.targetRevenueFin_idealSlope_error
    G hG v q m P E₁ E₂ p hpriceL hpriceM hpriceH hE₁ hE₂
  rw [hP] at hRraw
  have hR :
      |s.targetRevenueFin G hG v p - Rideal| ≤
        (s.lowGoods (G.outNeighbors v).card : ℝ) * E₁ +
        (s.middleGoods (G.outNeighbors v).card : ℝ) * E₂ := by
    exact hRraw
  have hW :
      |s.targetWirePaymentFin G hG v x p - Wideal| ≤
        wireError := hwire
  have hbound := actualResidual_of_idealWindow_error
    (s.targetRevenueFin G hG v p) Rideal
    (s.targetWirePaymentFin G hG v x p) Wideal
    b c (∑ u ∈ G.inNeighbors v, s.decodeThreshold G hG p u)
    ((s.lowGoods (G.outNeighbors v).card : ℝ) * E₁ +
      (s.middleGoods (G.outNeighbors v).card : ℝ) * E₂)
    wireError (1 / 4000) hR hW hIdeal
  simpa only [b, c] using hbound

end ThresholdMarketScale
end FairDivision.FE.Hardness
