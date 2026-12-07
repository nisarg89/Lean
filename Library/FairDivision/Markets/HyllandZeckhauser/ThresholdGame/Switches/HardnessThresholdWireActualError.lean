import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireDemandError
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireRowBound
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleSets

/-!
# Actual edge-fiber wire payment in Claim 3

The generic two-group payment estimate is specialized to the literal
square-market wire buyer, then summed over its `K` numbered copies.  The
low price `q` need only be close to one quarter of the source high price;
that comparison is an upstream Claim 2 input.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- One numbered buyer on an actual graph wire obeys the `25ε` high-good
payment error, using the literal three-value market row. -/
theorem wireBuyerFin_actualIdealPaymentError
    (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u) (a : Fin s.wireMultiplicity)
    (ε P q : ℝ) (hε : 0 ≤ ε)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 5)
    (hq0 : 0 ≤ q) (hqhi : q ≤ 11 / 10) (hq1 : q < 1)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (gL gH : Fin (s.marketSize G))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G u))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v.1))
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u), p g = q)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v.1), p g = P) :
    |(∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v.1),
        p g * x
          ((s.buyerEquivFin G)
            (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)) g) -
      hzWireIdealPaymentPerBuyer P q| ≤ 25 * ε := by
  exact hzWireRow_actualIdealPaymentError ε P q hε hPlo hPhi
    hq0 hqhi hq1 (s.marketValueFin G hG) x p hHZ
    ((s.buyerEquivFin G)
      (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G))
    (s.goodSetFin G hG (s.lowGoodSet G u))
    (s.goodSetFin G hG (s.highGoodSet G v.1))
    (s.wireLowHigh_disjoint G hG u v)
    gL gH hgL hgH hpriceL hpriceH
    (s.wireBuyer_marketValueFin_eq G hG u v a)

/-- Summed actual high payment of one wire fiber versus its encoded
ideal payment.  The proof does not assume all incoming wires share the
same source price. -/
theorem wireBuyerSetFin_actualIdealPaymentError
    (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u)
    (ε P q pSource E : ℝ) (hε : 0 ≤ ε)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 5)
    (hq0 : 0 ≤ q) (hqhi : q ≤ 11 / 10) (hq1 : q < 1)
    (hqSource0 : 0 ≤ pSource / 4)
    (hqSourceHi : pSource / 4 ≤ 11 / 10)
    (hE : 0 ≤ E) (hqDiff : |q - pSource / 4| ≤ E)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (gL gH : Fin (s.marketSize G))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G u))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v.1))
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u), p g = q)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v.1), p g = P) :
    |(∑ i ∈ s.buyerSetFin G (s.wireBuyerSet G u v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v.1), p g * x i g) -
      ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ) pSource P| ≤
      (s.wireMultiplicity : ℝ) * (25 * ε + 4 * E) := by
  classical
  let I := s.buyerSetFin G (s.wireBuyerSet G u v)
  let H := s.goodSetFin G hG (s.highGoodSet G v.1)
  have hrow : ∀ i ∈ I,
      |(∑ g ∈ H, p g * x i g) -
        hzWireIdealPaymentPerBuyer P q| ≤ 25 * ε := by
    intro i hi
    have hi' := (s.mem_buyerSetFin_iff G (s.wireBuyerSet G u v) i).mp hi
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi'
    have hindex : i = (s.buyerEquivFin G)
        (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G) := by
      calc
        i = (s.buyerEquivFin G) ((s.buyerEquivFin G).symm i) :=
          ((s.buyerEquivFin G).apply_symm_apply i).symm
        _ = (s.buyerEquivFin G)
          (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G) :=
          congrArg (s.buyerEquivFin G) ha.symm
    rw [hindex]
    exact s.wireBuyerFin_actualIdealPaymentError G hG u v a
      ε P q hε hPlo hPhi hq0 hqhi hq1 x p hHZ
      gL gH hgL hgH hpriceL hpriceH
  have hagg := hzWirePopulation_actualIdealError I
    (fun i => ∑ g ∈ H, p g * x i g)
    ε P q (pSource / 4) E hPlo hPhi hq0 hqhi
    hqSource0 hqSourceHi hE hqDiff hrow
  have hcard : I.card = s.wireMultiplicity := by
    dsimp [I]
    rw [s.buyerSetFin_card G, s.wireBuyerSet_card G u v]
  rw [hcard] at hagg
  have hideal := hzWireIdealPaymentPerBuyer_sum_eq_scale
    I P pSource
  rw [hcard] at hideal
  simpa only [I, H, hideal] using hagg

end ThresholdMarketScale
end FairDivision.FE.Hardness
