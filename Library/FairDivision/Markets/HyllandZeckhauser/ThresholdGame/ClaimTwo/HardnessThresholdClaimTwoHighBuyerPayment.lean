import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireRoleEquiv
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdHighTargetRevenue
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireTotal

/-!
# Claim 2 high-target clearing with the actual incoming-wire bound

This joins the two independently defined incoming-wire populations and
uses the `≤9` wire-payment estimate directly in the high-good clearing
identity. The market has 32 high goods, each priced at least `7/2`, so
upper buyers must make positive high-good expenditure. No unproved
outside-purchaser term is introduced: restricted HZ gives zero
expenditure to buyers who do not value the high group.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The role-filtered incoming population in high-good clearing is the
same square-indexed population used by the Claim 2 wire estimate. -/
theorem highTargetIncomingPayersFin_eq_incomingWireBuyerSetFin
    (v : Fin n) :
    s.highTargetIncomingPayersFin G v =
      s.buyerSetFin G (s.incomingWireBuyerSet G v) := by
  classical
  ext i
  simp only [highTargetIncomingPayersFin, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact (s.mem_incomingWireBuyerSetFin_iff_wireRole G v i).symm

/-- Claim 2's actual high-good revenue gap after substituting the two
benchmark wire estimates. The remaining price windows are precisely the
outputs of Claim 1, not a separate rowwise spending hypothesis. -/
theorem upperBuyer_highTargetExpenditure_ge_half_of_HZ
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P δ : ℝ) (q : Fin n → ℝ)
    (hε : 0 ≤ ε) (hP : 7 / 2 ≤ P)
    (hδ : δ = 3 / (16 * (s.k : ℝ)))
    (hsmall : (s.k : ℝ) * ε ≤ 1 / 2000)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
      p g = P)
    (hpriceL : ∀ u ∈ G.inNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u), p g = q u)
    (hqhi : ∀ u ∈ G.inNeighbors v, q u ≤ 11 / 10)
    (hqlower : ∀ u ∈ G.inNeighbors v,
      1 - δ - 59 * ε ≤ q u) :
    1 / 2 ≤
      ∑ i ∈ s.highTargetUpperPayersFin G v,
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
          p g * x i g := by
  classical
  let H := s.goodSetFin G hG (s.highGoodSet G v)
  have hHcard : H.card = 32 := by
    dsimp only [H]
    rw [s.goodSetFin_card G hG, s.highGoodSet_card G v]
    rfl
  have hrev : (10 : ℝ) ≤ ∑ g ∈ H, p g := by
    calc
      (10 : ℝ) ≤ (32 : ℝ) * P := by linarith
      _ = (H.card : ℝ) * P := by
        rw [hHcard]
        norm_num
      _ = ∑ g ∈ H, p g := by
        calc
          (H.card : ℝ) * P = ∑ _g ∈ H, P := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ g ∈ H, p g := by
            apply Finset.sum_congr rfl
            intro g hg
            exact (hpriceH g hg).symm
  have hwire := s.incomingWireHighExpenditure_le_nine_of_HZ
    G hG v ε P δ q hε hP hδ hsmall x p hHZ
    hpriceH hpriceL hqhi hqlower
  have haccount := s.highTarget_revenue_eq_upperAndIncoming
    G hG v ε x p hHZ
  rw [s.highTargetIncomingPayersFin_eq_incomingWireBuyerSetFin G v]
    at haccount
  dsimp only [H] at hrev
  linarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
