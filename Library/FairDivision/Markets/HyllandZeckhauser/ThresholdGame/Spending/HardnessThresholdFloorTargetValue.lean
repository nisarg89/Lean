import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferenceRevenue

/-!
# Floor-buyer target values in the square threshold market

The three exact utility entries used in the low/middle target-price part of
Panageas et al., Lemma 4.20 Claim 1. These are
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- A named floor buyer values her own low goods at one half. -/
theorem floorBuyerFin_lowValue (hG : G.IsAdmissible)
    (v : Fin n) (i g : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hg : g ∈ s.goodSetFin G hG (s.lowGoodSet G v)) :
    s.marketValueFin G hG i g = 1 / 2 := by
  classical
  have hi' := (s.mem_buyerSetFin_iff G (s.floorBuyerSet G v) i).mp hi
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi'
  have hg' := (s.mem_lowGoodSet_iff_goodRole G v
    ((s.goodEquivFin G hG).symm g)).mp
    ((s.mem_goodSetFin_iff G hG (s.lowGoodSet G v) g).mp hg)
  change ((s.marketUtility G ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm g) : ℚ) : ℝ) = 1 / 2
  rw [← ha]
  have hu : s.marketUtility G
      (⟨v, .inr (.inr (.inl a))⟩ : s.ListedBuyer G)
      ((s.goodEquivFin G hG).symm g) = (1 / 2 : ℚ) := by
    simp [marketUtility, buyerRole, hg']
  simpa using congrArg (fun z : ℚ => (z : ℝ)) hu

/-- A named floor buyer values her own middle goods at one. -/
theorem floorBuyerFin_middleValue (hG : G.IsAdmissible)
    (v : Fin n) (i g : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hg : g ∈ s.goodSetFin G hG (s.middleGoodSet G v)) :
    s.marketValueFin G hG i g = 1 := by
  classical
  have hi' := (s.mem_buyerSetFin_iff G (s.floorBuyerSet G v) i).mp hi
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi'
  have hg' := (s.mem_middleGoodSet_iff_goodRole G v
    ((s.goodEquivFin G hG).symm g)).mp
    ((s.mem_goodSetFin_iff G hG (s.middleGoodSet G v) g).mp hg)
  change ((s.marketUtility G ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm g) : ℚ) : ℝ) = 1
  rw [← ha]
  have hu : s.marketUtility G
      (⟨v, .inr (.inr (.inl a))⟩ : s.ListedBuyer G)
      ((s.goodEquivFin G hG).symm g) = (1 : ℚ) := by
    simp [marketUtility, buyerRole, hg']
  simpa using congrArg (fun z : ℚ => (z : ℝ)) hu

/-- A named floor buyer values her own floor-reference goods at one. -/
theorem floorBuyerFin_referenceValue (hG : G.IsAdmissible)
    (v : Fin n) (i g : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hg : g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v)) :
    s.marketValueFin G hG i g = 1 := by
  classical
  have hi' := (s.mem_buyerSetFin_iff G (s.floorBuyerSet G v) i).mp hi
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi'
  have hg' := (s.mem_floorReferenceGoodSet_iff_goodRole G v
    ((s.goodEquivFin G hG).symm g)).mp
    ((s.mem_goodSetFin_iff G hG (s.floorReferenceGoodSet G v) g).mp hg)
  change ((s.marketUtility G ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm g) : ℚ) : ℝ) = 1
  rw [← ha]
  have hu : s.marketUtility G
      (⟨v, .inr (.inr (.inl a))⟩ : s.ListedBuyer G)
      ((s.goodEquivFin G hG).symm g) = (1 : ℚ) := by
    simp [marketUtility, buyerRole, hg']
  simpa using congrArg (fun z : ℚ => (z : ℝ)) hu

end ThresholdMarketScale
end FairDivision.FE.Hardness
