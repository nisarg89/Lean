import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireRowBound
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireHighBound

/-!
# Claim 2 incoming-wire expenditure in the actual market

This combines the actual wire-row HZ benchmark bound with the exact
incoming population count. Claim 1's low and high price window and
role-uniform group prices remain explicit inputs. The conclusion is the
manuscript's total incoming-wire high expenditure at most nine.

-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Both valued good groups have an actual square-market representative
on every directed wire. -/
theorem wireBuyer_goodRepresentatives (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u) :
    ∃ gL : Fin (s.marketSize G),
      gL ∈ s.goodSetFin G hG (s.lowGoodSet G u) ∧
      ∃ gH : Fin (s.marketSize G),
        gH ∈ s.goodSetFin G hG (s.highGoodSet G v.1) := by
  classical
  have hL : (s.goodSetFin G hG (s.lowGoodSet G u)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG, s.lowGoodSet_card G u]
    unfold lowGoods
    omega
  have hH : (s.goodSetFin G hG (s.highGoodSet G v.1)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG, s.highGoodSet_card G v.1]
    unfold highGoods
    omega
  obtain ⟨gL, hgL⟩ := hL
  obtain ⟨gH, hgH⟩ := hH
  exact ⟨gL, hgL, gH, hgH⟩

/-- The Claim 2 incoming-wire `≤9` estimate for the exact square market.
Every price-window premise is the output of the preceding Claim 1 chain;
there is no separate rowwise spending hypothesis. -/
theorem incomingWireHighExpenditure_le_nine_of_HZ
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
    (∑ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
        p g * x i g) ≤ 9 := by
  classical
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    have hk : (0 : ℝ) < s.k := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
    positivity
  apply s.incomingWireHighExpenditure_le_nine G hG v ε δ hε
    hδ hsmall x p
  intro i hi
  have hiTyped :=
    (s.mem_buyerSetFin_iff G (s.incomingWireBuyerSet G v) i).mp hi
  obtain ⟨source, hfiber⟩ :=
    (s.mem_incomingWireBuyerSet_iff G v
      ((s.buyerEquivFin G).symm i)).mp hiTyped
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hfiber
  let edge : G.outNeighbors source.1 := incomingAsOutgoing G v source
  have hindex : i = (s.buyerEquivFin G)
      (⟨source.1, .inr (.inr (.inr (.inl (a, edge))))⟩ :
        s.ListedBuyer G) := by
    calc
      i = (s.buyerEquivFin G) ((s.buyerEquivFin G).symm i) :=
        ((s.buyerEquivFin G).apply_symm_apply i).symm
      _ = (s.buyerEquivFin G)
          (⟨source.1, .inr (.inr (.inr (.inl (a, edge))))⟩ :
            s.ListedBuyer G) := congrArg (s.buyerEquivFin G) ha.symm
  rw [hindex]
  obtain ⟨gL, hgL, gH, hgH⟩ :=
    s.wireBuyer_goodRepresentatives G hG source.1 edge
  have hq0 : 0 ≤ q source.1 := by
    rw [← hpriceL source.1 source.2 gL hgL]
    exact hHZ.2.1 gL
  exact s.wireBuyer_highExpenditure_le_of_HZ G hG
    source.1 edge a ε P (q source.1) δ
    hε hδ0 hP hq0
    (hqhi source.1 source.2)
    (hqlower source.1 source.2)
    x p hHZ
    (hpriceL source.1 source.2)
    (by simpa only [edge, incomingAsOutgoing] using hpriceH)
    gL gH hgL hgH

end ThresholdMarketScale
end FairDivision.FE.Hardness
