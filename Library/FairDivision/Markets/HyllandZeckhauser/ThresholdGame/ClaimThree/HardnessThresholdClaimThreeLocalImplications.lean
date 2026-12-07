import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowerNearBudget
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdTargetAccountSwitch
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketDecoderBasic

/-!
# Actual-market two-sided local threshold implication

This composes the named target-revenue partition and lower-link near-budget
bound with the already isolated Claim 3 sign arithmetic.  The incoming
wire payment error, ideal residual/clipping estimate, and the two
reduced-slack switch bounds remain visible premises, to be supplied by
their separate market lemmas.  It makes no unconditional hardness claim.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The two final threshold implications for one actual vertex, with the
lower-link account error discharged by its HZ demand dual. -/
theorem localThresholdImplications_of_claimThreeMarketBounds
    (hG : G.IsAdmissible) (v : Fin n)
    (κ δ ε c idealWire wireError floorLeak upperDeficit : ℝ)
    (hε : 0 ≤ ε) (hmargin : 2 * δ < κ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hLprice : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      3 / 4 ≤ p g)
    (hMprice : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      3 / 2 ≤ p g)
    (gM : Fin (s.marketSize G))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hMcap : p gM ≤ 3)
    (hwire :
      |s.targetWirePaymentFin G hG v x p - idealWire| ≤ wireError)
    (happrox :
      |(s.targetRevenueFin G hG v p -
          ((s.targetRolePayersFin G
            (fun r => r = .lower v)).card : ℝ) - c - idealWire) / 2 -
        ((∑ u ∈ G.inNeighbors v,
          s.decodeThreshold G hG p u) - 1 / 2)| ≤ δ)
    (hupperBudget :
      s.targetUpperPaymentFin G hG v x p - c ≤ c * ε)
    (hfloorNonneg : 0 ≤ s.targetFloorPaymentFin G hG v x p)
    (hfloorOff : κ < s.decodeThreshold G hG p v →
      s.targetFloorPaymentFin G hG v x p ≤ floorLeak)
    (hupperOn : s.decodeThreshold G hG p v < 1 - κ →
      c - s.targetUpperPaymentFin G hG v x p ≤ upperDeficit)
    (hpositiveSmall : floorLeak + c * ε +
      6 * ((s.targetRolePayersFin G
        (fun r => r = .lower v)).card : ℝ) * ε + wireError ≤ κ)
    (hnegativeSmall : upperDeficit +
      (6 * ((s.targetRolePayersFin G
        (fun r => r = .lower v)).card : ℝ) * ε + wireError) ≤ κ) :
    s.LocalThresholdImplications G hG κ p v := by
  let b : ℝ :=
    ((s.targetRolePayersFin G (fun r => r = .lower v)).card : ℝ)
  let Φ : ℝ := s.targetRevenueFin G hG v p - b - c - idealWire
  let W : ℝ := s.targetFloorPaymentFin G hG v x p
  let V : ℝ := s.targetUpperPaymentFin G hG v x p
  let aerr : ℝ := 6 * b * ε + wireError
  have hlower := s.targetLowerPaymentFin_abs_budgetError G hG v
    ε hε x p hHZ hLprice hMprice gM hgM hMcap
  have haccount : |Φ - (W + (V - c))| ≤ aerr :=
    s.targetAccountFin_error_of_paymentErrors G hG v ε x p hHZ
      b c idealWire (6 * b * ε) wireError hlower hwire
  have hresult := thresholdImplications_of_targetAccount
    κ δ (∑ u ∈ G.inNeighbors v, s.decodeThreshold G hG p u)
    (s.decodeThreshold G hG p v) Φ c ε aerr floorLeak upperDeficit
    W V hmargin happrox haccount hupperBudget hfloorNonneg
    hfloorOff hupperOn
    (by simpa only [aerr, b, add_assoc] using hpositiveSmall)
    (by simpa only [aerr, b] using hnegativeSmall)
  exact hresult

end ThresholdMarketScale
end FairDivision.FE.Hardness
