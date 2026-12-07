import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneHighSlack

/-!
# Aggregate upper-buyer alternative mass under a high-price deficit

The concrete upper-buyer value rows and the common HZ reduced-slack bound
control their total middle and upper-reference **quantity**. Converting this
to a constant expenditure cap, uniformly when either alternative price is
large, is a separate step of the manuscript's Claim 1 argument.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- With the actual named upper-buyer population, a deficit of `Δ` in the
high price forces a quantitative bound on total alternative quantity. The
chosen goods merely witness the three nonempty option groups. -/
theorem upperBuyerFin_alternativeMass_of_highPriceDeficit
    (hG : G.IsAdmissible) (v : Fin n)
    (gH gM gU : Fin (s.marketSize G))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hgU : gU ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v))
    (ε rF rU m pHigh β μ Δ : ℝ)
    (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : p gH = pHigh)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
      p g = rU)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hm : rF - 64 * ε ≤ m)
    (hrU : rF ≤ rU)
    (hp : pHigh ≤ 2 * rF - Δ)
    (hΔ : 256 * ε ≤ Δ) :
    (β * (Δ / 4)) *
        (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
          bundleMass x
            (s.goodSetFin G hG (s.middleGoodSet G v) ∪
              s.goodSetFin G hG (s.upperReferenceGoodSet G v)) i) ≤
      (2 * ε) *
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) := by
  classical
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  let U := s.goodSetFin G hG (s.upperReferenceGoodSet G v)
  apply hzPopulationMass_mul_slack_le_twoError
    ε (β * (Δ / 4)) hε (s.marketValueFin G hG) x p hHZ
    I (M ∪ U) β μ hdual
  intro i hi g hg
  rcases Finset.mem_union.mp hg with hgM' | hgU'
  · exact (s.upperBuyerFin_alternativeSlack_of_highPriceDeficit
      G hG v i gH g gU hi hgH hgM' hgU
      ε rF rU m pHigh β μ Δ hε p
      hpriceH (hpriceM g hgM') (hpriceU gU hgU)
      (hdual i hi) hm hrU hp hΔ).1
  · exact (s.upperBuyerFin_alternativeSlack_of_highPriceDeficit
      G hG v i gH gM g hi hgH hgM hgU'
      ε rF rU m pHigh β μ Δ hε p
      hpriceH (hpriceM gM hgM) (hpriceU g hgU')
      (hdual i hi) hm hrU hp hΔ).2

end ThresholdMarketScale
end FairDivision.FE.Hardness
