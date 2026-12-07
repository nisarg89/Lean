import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeMarketLocalClosure
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorAverageRows

/-!
# Canonical finite representatives of Claim 3 good groups

The market uses a positive number of low, middle, and high goods at
every admissible graph vertex.  These existence facts supply the
representatives consumed by the common-dual and incident-wire lemmas.
No semantic choice is made by the certificate's final theorem: every
good in each group has the same equalized price.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem lowGoodSetFin_nonempty
    (hG : G.IsAdmissible) (v : Fin n) :
    (s.goodSetFin G hG (s.lowGoodSet G v)).Nonempty := by
  apply Finset.card_pos.mp
  rw [s.goodSetFin_card G hG, s.lowGoodSet_card G v]
  unfold lowGoods
  omega

theorem middleGoodSetFin_nonempty
    (hG : G.IsAdmissible) (v : Fin n) :
    (s.goodSetFin G hG (s.middleGoodSet G v)).Nonempty := by
  have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
  have hko : s.k ≤ s.k * (G.outNeighbors v).card := by
    simpa using Nat.mul_le_mul_left s.k ho
  have hk : 28032 ≤ s.k * (G.outNeighbors v).card :=
    s.k_lower.trans hko
  have hcount :
      0 < 2 * (s.k * (G.outNeighbors v).card) - 96 := by
    omega
  apply Finset.card_pos.mp
  rw [s.goodSetFin_card G hG, s.middleGoodSet_card G v]
  simpa only [middleGoods, mul_assoc] using hcount

theorem highGoodSetFin_nonempty
    (hG : G.IsAdmissible) (v : Fin n) :
    (s.goodSetFin G hG (s.highGoodSet G v)).Nonempty := by
  apply Finset.card_pos.mp
  rw [s.goodSetFin_card G hG, s.highGoodSet_card G v]
  exact (by decide : 0 < 32)

theorem claimThree_namedGoodRepresentatives
    (hG : G.IsAdmissible) (v : Fin n) :
    ∃ gL gM gH gR : Fin (s.marketSize G),
      gL ∈ s.goodSetFin G hG (s.lowGoodSet G v) ∧
      gM ∈ s.goodSetFin G hG (s.middleGoodSet G v) ∧
      gH ∈ s.goodSetFin G hG (s.highGoodSet G v) ∧
      gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v) := by
  obtain ⟨gL, hgL⟩ := s.lowGoodSetFin_nonempty G hG v
  obtain ⟨gM, hgM⟩ := s.middleGoodSetFin_nonempty G hG v
  obtain ⟨gH, hgH⟩ := s.highGoodSetFin_nonempty G hG v
  obtain ⟨gR, hgR⟩ := s.floorBuyerFin_reference_nonempty G hG v
  exact ⟨gL, gM, gH, gR, hgL, hgM, hgH, hgR⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
