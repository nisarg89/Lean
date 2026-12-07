import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorClaimOneLower

/-!
# Actual upper-buyer option values in the square threshold market

These three row identities connect the high-price comparison in Claim 1 to
the concrete Table 2 market, rather than an abstract three-option buyer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- An upper buyer values the local high group at one. -/
theorem upperBuyerFin_highValue (hG : G.IsAdmissible)
    (v : Fin n) (i g : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.upperBuyerSet G v))
    (hg : g ∈ s.goodSetFin G hG (s.highGoodSet G v)) :
    s.marketValueFin G hG i g = 1 := by
  classical
  have hi' := (s.mem_buyerSetFin_iff G (s.upperBuyerSet G v) i).mp hi
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi'
  have hg' := (s.mem_highGoodSet_iff_goodRole G v
    ((s.goodEquivFin G hG).symm g)).mp
    ((s.mem_goodSetFin_iff G hG (s.highGoodSet G v) g).mp hg)
  change ((s.marketUtility G ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm g) : ℚ) : ℝ) = 1
  rw [← ha]
  have hu : s.marketUtility G
      (⟨v, .inr (.inl a)⟩ : s.ListedBuyer G)
      ((s.goodEquivFin G hG).symm g) = (1 : ℚ) := by
    simp [marketUtility, buyerRole, hg']
  exact_mod_cast hu

/-- An upper buyer values the local middle group at one half. -/
theorem upperBuyerFin_middleValue (hG : G.IsAdmissible)
    (v : Fin n) (i g : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.upperBuyerSet G v))
    (hg : g ∈ s.goodSetFin G hG (s.middleGoodSet G v)) :
    s.marketValueFin G hG i g = 1 / 2 := by
  classical
  have hi' := (s.mem_buyerSetFin_iff G (s.upperBuyerSet G v) i).mp hi
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi'
  have hg' := (s.mem_middleGoodSet_iff_goodRole G v
    ((s.goodEquivFin G hG).symm g)).mp
    ((s.mem_goodSetFin_iff G hG (s.middleGoodSet G v) g).mp hg)
  change ((s.marketUtility G ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm g) : ℚ) : ℝ) = 1 / 2
  rw [← ha]
  have hu : s.marketUtility G
      (⟨v, .inr (.inl a)⟩ : s.ListedBuyer G)
      ((s.goodEquivFin G hG).symm g) = (1 / 2 : ℚ) := by
    simp [marketUtility, buyerRole, hg']
  rw [hu]
  norm_num

/-- An upper buyer values the local upper-reference group at one half. -/
theorem upperBuyerFin_referenceValue (hG : G.IsAdmissible)
    (v : Fin n) (i g : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.upperBuyerSet G v))
    (hg : g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v)) :
    s.marketValueFin G hG i g = 1 / 2 := by
  classical
  have hi' := (s.mem_buyerSetFin_iff G (s.upperBuyerSet G v) i).mp hi
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi'
  have hg' := (s.mem_upperReferenceGoodSet_iff_goodRole G v
    ((s.goodEquivFin G hG).symm g)).mp
    ((s.mem_goodSetFin_iff G hG (s.upperReferenceGoodSet G v) g).mp hg)
  change ((s.marketUtility G ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm g) : ℚ) : ℝ) = 1 / 2
  rw [← ha]
  have hu : s.marketUtility G
      (⟨v, .inr (.inl a)⟩ : s.ListedBuyer G)
      ((s.goodEquivFin G hG).symm g) = (1 / 2 : ℚ) := by
    simp [marketUtility, buyerRole, hg']
  rw [hu]
  norm_num

end ThresholdMarketScale
end FairDivision.FE.Hardness
