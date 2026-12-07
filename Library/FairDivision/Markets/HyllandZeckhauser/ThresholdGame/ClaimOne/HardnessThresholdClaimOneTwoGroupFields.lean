import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneTwoHighWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketGroupPrice
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperReferencePrice

/-!
# Common prices for named threshold-market good roles

After replacing reported prices by the minimum in each utility-identical
role, every nonempty named good group has one price. This file supplies
the low, middle, high, and upper-reference price fields used by the
actual Claim 1/2 window; the floor-reference field was already proved in
`HardnessThresholdFloorReferencePrice`.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- All goods with a fixed role tag receive the same group-minimum price.
The nonempty set fixes a concrete value for that common price. -/
theorem groupMinimumPrice_uniform_of_tag
    (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℝ)
    (C : Finset (Fin (s.marketSize G))) (tag : GoodRole n)
    (hC : C.Nonempty)
    (htag : ∀ g ∈ C, s.marketGoodGroupTag G hG g = tag) :
    ∃ r : ℝ, ∀ g ∈ C,
      hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = r := by
  obtain ⟨g₀, hg₀⟩ := hC
  refine ⟨hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g₀,
    ?_⟩
  intro g hg
  exact hzGroupMinimumPrice_eq_of_tag
    (s.marketGoodGroupTag G hG) p g g₀
    ((htag g hg).trans (htag g₀ hg₀).symm)

/-- Every low-good group is nonempty and has a single equalized price. -/
theorem lowGroup_minPrice_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (p : Fin (s.marketSize G) → ℝ) :
    ∃ q : ℝ, ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = q := by
  have hC : (s.goodSetFin G hG (s.lowGoodSet G v)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG (s.lowGoodSet G v),
      s.lowGoodSet_card G v]
    unfold lowGoods
    omega
  apply s.groupMinimumPrice_uniform_of_tag G hG p
    (s.goodSetFin G hG (s.lowGoodSet G v)) (.low v) hC
  intro g hg
  unfold marketGoodGroupTag
  exact (s.mem_lowGoodSet_iff_goodRole G v _).mp
    ((s.mem_goodSetFin_iff G hG (s.lowGoodSet G v) g).mp hg)

/-- Every middle-good group is nonempty and has a single equalized price. -/
theorem middleGroup_minPrice_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (p : Fin (s.marketSize G) → ℝ) :
    ∃ m : ℝ, ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = m := by
  have hC : (s.goodSetFin G hG (s.middleGoodSet G v)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG (s.middleGoodSet G v),
      s.middleGoodSet_card G v]
    have hout : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
    have hko : 28032 ≤ s.k * (G.outNeighbors v).card := by
      apply s.k_lower.trans
      simpa using Nat.mul_le_mul_left s.k hout
    unfold middleGoods
    simp only [mul_assoc]
    omega
  apply s.groupMinimumPrice_uniform_of_tag G hG p
    (s.goodSetFin G hG (s.middleGoodSet G v)) (.middle v) hC
  intro g hg
  unfold marketGoodGroupTag
  exact (s.mem_middleGoodSet_iff_goodRole G v _).mp
    ((s.mem_goodSetFin_iff G hG (s.middleGoodSet G v) g).mp hg)

/-- Every high-good group has exactly thirty-two goods and a single
equalized price. -/
theorem highGroup_minPrice_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (p : Fin (s.marketSize G) → ℝ) :
    ∃ P : ℝ, ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
      hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = P := by
  have hC : (s.goodSetFin G hG (s.highGoodSet G v)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG (s.highGoodSet G v),
      s.highGoodSet_card G v]
    norm_num [highGoods]
  apply s.groupMinimumPrice_uniform_of_tag G hG p
    (s.goodSetFin G hG (s.highGoodSet G v)) (.high v) hC
  intro g hg
  unfold marketGoodGroupTag
  exact (s.mem_highGoodSet_iff_goodRole G v _).mp
    ((s.mem_goodSetFin_iff G hG (s.highGoodSet G v) g).mp hg)

/-- The upper-reference group has a single equalized price. -/
theorem upperReferenceGroup_minPrice_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (p : Fin (s.marketSize G) → ℝ) :
    ∃ rU : ℝ,
      ∀ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
        hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = rU := by
  have hC :
      (s.goodSetFin G hG (s.upperReferenceGoodSet G v)).Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG (s.upperReferenceGoodSet G v)]
    exact Finset.card_pos.mpr (s.upperReferenceGoodSet_nonempty G v)
  apply s.groupMinimumPrice_uniform_of_tag G hG p
    (s.goodSetFin G hG (s.upperReferenceGoodSet G v))
    (.upperReference v) hC
  intro g hg
  unfold marketGoodGroupTag
  exact (s.mem_upperReferenceGoodSet_iff_goodRole G v _).mp
    ((s.mem_goodSetFin_iff G hG (s.upperReferenceGoodSet G v) g).mp hg)

end ThresholdMarketScale
end FairDivision.FE.Hardness
