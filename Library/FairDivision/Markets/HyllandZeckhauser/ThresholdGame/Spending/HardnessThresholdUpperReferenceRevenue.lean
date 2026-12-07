import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperReferencePrice
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZReferenceRevenue

/-!
# Upper-reference revenue and nominal price cap

The named upper buyers and upper-reference anchors are the only approved
buyers for this group. This module uses that pointwise zero-utility fact as
an explicit premise while proving all count and price arithmetic. A separate
role-classification lemma must discharge the premise for the actual market.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Upper-reference revenue charged to the two named populations. -/
theorem upperReference_revenue_le_namedBudgets
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = r)
    (hzero : ∀ i ∉ s.buyerSetFin G
      (s.upperBuyerSet G v ∪ s.upperAnchorSet G v),
      ∀ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
        s.marketValueFin G hG i g = 0) :
    (s.upperReferenceGoods (G.outNeighbors v).card : ℝ) * r ≤
      ((s.upperBuyers (G.outNeighbors v).card : ℝ) +
        (s.upperAnchors (G.outNeighbors v).card : ℝ)) * (1 + ε) := by
  classical
  let H := s.goodSetFin G hG (s.upperReferenceGoodSet G v)
  let J := s.buyerSetFin G
    (s.upperBuyerSet G v ∪ s.upperAnchorSet G v)
  have hraw := hzUniformGroup_revenue_le_approverBudgets ε r
    (s.marketValueFin G hG) x p hHZ H J hprice hzero
  have hcard : J.card ≤
      s.upperBuyers (G.outNeighbors v).card +
        s.upperAnchors (G.outNeighbors v).card := by
    dsimp [J]
    rw [s.buyerSetFin_card G]
    calc
      (s.upperBuyerSet G v ∪ s.upperAnchorSet G v).card ≤
          (s.upperBuyerSet G v).card +
            (s.upperAnchorSet G v).card :=
        Finset.card_union_le _ _
      _ = _ := by rw [s.upperBuyerSet_card G v,
        s.upperAnchorSet_card G v]
  have hcardR : (J.card : ℝ) ≤
      (s.upperBuyers (G.outNeighbors v).card : ℝ) +
        (s.upperAnchors (G.outNeighbors v).card : ℝ) := by
    exact_mod_cast hcard
  have hcount : H.card = s.upperReferenceGoods
      (G.outNeighbors v).card := by
    simpa [H] using (s.goodSetFin_card G hG
      (s.upperReferenceGoodSet G v)).trans
        (s.upperReferenceGoodSet_card G v)
  rw [hcount] at hraw
  have hmul := mul_le_mul_of_nonneg_right hcardR
    (by linarith : 0 ≤ 1 + ε)
  exact hraw.trans hmul

/-- The one-extra-upper-buyer surcharge is exactly half the reference
tolerance times upper-reference supply. -/
theorem upperReference_surchargeRatio (o : ℕ) :
    (s.upperBuyers o : ℝ) + 1 =
      (((s.referenceTolerance : ℚ) : ℝ) / 2) *
        (s.upperReferenceGoods o : ℝ) := by
  have hkNat : 0 < s.k := by
    have hkBound := s.k_lower
    omega
  have hk : (s.k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hkNat)
  have hr : (s.r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt s.r_positive)
  unfold referenceTolerance upperReferenceGoods
  push_cast
  field_simp [hk, hr]
  ring

/-- The nominal upper-reference cap, given the exact approver
classification. Unlike a generic outside-spending allowance, restricted HZ
makes unapproved expenditure zero. -/
theorem upperReferencePrice_nominalUpper_of_approver
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = r)
    (hzero : ∀ i ∉ s.buyerSetFin G
      (s.upperBuyerSet G v ∪ s.upperAnchorSet G v),
      ∀ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
        s.marketValueFin G hG i g = 0) :
    r ≤ (((s.upperEndpoint : ℚ) : ℝ) +
      ((s.referenceTolerance : ℚ) : ℝ)) / 2 * (1 + ε) := by
  let o := (G.outNeighbors v).card
  let S := s.upperReferenceGoods o
  let C := s.upperBuyers o
  let A := s.upperAnchors o
  have hS : 0 < (S : ℝ) := by
    have hnonempty := s.upperReferenceGoodSet_nonempty G v
    have hcard : 0 < S := by
      simpa only [s.upperReferenceGoodSet_card G v] using
        (Finset.card_pos.mpr hnonempty)
    exact_mod_cast hcard
  have hratio := s.upperReference_nominalRatio o
  have hsurcharge := s.upperReference_surchargeRatio o
  have hraw := s.upperReference_revenue_le_namedBudgets G hG v
    ε r hε x p hHZ hprice hzero
  have hC : (C : ℝ) ≤
      (((s.referenceTolerance : ℚ) : ℝ) / 2) * (S : ℝ) := by
    dsimp [C, S]
    linarith [hsurcharge]
  have hsum : (C : ℝ) + (A : ℝ) ≤
      (((s.upperEndpoint : ℚ) : ℝ) +
        ((s.referenceTolerance : ℚ) : ℝ)) / 2 * (S : ℝ) := by
    dsimp [A, S]
    rw [hratio]
    nlinarith [hC]
  have hmul := mul_le_mul_of_nonneg_right hsum
    (by linarith : 0 ≤ 1 + ε)
  have hscaled : (S : ℝ) * r ≤
      (S : ℝ) *
        ((((s.upperEndpoint : ℚ) : ℝ) +
          ((s.referenceTolerance : ℚ) : ℝ)) / 2 * (1 + ε)) := by
    dsimp [S, C, A] at hraw hmul ⊢
    nlinarith [hraw, hmul]
  exact le_of_mul_le_mul_left hscaled hS

end ThresholdMarketScale
end FairDivision.FE.Hardness
