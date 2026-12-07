import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireLowPopulationError
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdWireActualError

/-!
# Outgoing low payment on one actual wire fiber

The low-payment analogue of the named incoming high-payment theorem.  Its
ideal is `K−idealWireHighPayment`, exactly the outgoing term of the
finite incident-wire residual.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem wireBuyerSetFin_lowActualIdealPaymentError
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
        ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G u), p g * x i g) -
      ((s.wireMultiplicity : ℝ) -
        ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ) pSource P)| ≤
      (s.wireMultiplicity : ℝ) * (35 * ε + 4 * E) := by
  classical
  let I := s.buyerSetFin G (s.wireBuyerSet G u v)
  let L := s.goodSetFin G hG (s.lowGoodSet G u)
  have hrow : ∀ i ∈ I,
      |(∑ g ∈ L, p g * x i g) -
        (1 - hzWireIdealPaymentPerBuyer P q)| ≤ 35 * ε := by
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
    exact s.wireBuyerFin_lowActualIdealPaymentError G hG
      u v a ε P q hε hPlo hPhi hq0 hqhi hq1
      x p hHZ gL gH hgL hgH hpriceL hpriceH
  have hagg := hzWireLowPopulation_actualIdealError I
    (fun i => ∑ g ∈ L, p g * x i g)
    ε P q (pSource / 4) E hPlo hPhi hq0 hqhi
    hqSource0 hqSourceHi hE hqDiff hrow
  have hcard : I.card = s.wireMultiplicity := by
    dsimp [I]
    rw [s.buyerSetFin_card G, s.wireBuyerSet_card G u v]
  rw [hcard] at hagg
  have hideal := hzWireIdealPaymentPerBuyer_sum_eq_scale I P pSource
  rw [hcard] at hideal
  simpa only [I, L, hideal] using hagg

end ThresholdMarketScale
end FairDivision.FE.Hardness
