import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericTagTable

/-!
# Cartesian product form of the FE market's numeric tag array

The source reduction can first populate one buyer-descriptor array and one
good-descriptor array. The valuation tags are then obtained by a rectangular
product scan. This identity avoids recomputing any tagged finite
equivalences in the inner loop.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Product scan of the two numeric descriptor arrays. -/
def descriptorProductTags : List ℕ :=
  (s.buyerDescriptorTable G).flatMap (fun b =>
    (s.goodDescriptorTable G hG).map (numericMarketTag b))

/-- This product scan has the manuscript's row-major matrix order. -/
theorem descriptorProductTags_eq_marketNumericTagTable :
    s.descriptorProductTags G hG =
      s.marketNumericTagTable G hG := by
  simp [descriptorProductTags, marketNumericTagTable,
    buyerDescriptorTable, goodDescriptorTable,
    List.flatMap_map, List.map_map, Function.comp_def]

theorem descriptorProductTags_eq_marketTagTable :
    s.descriptorProductTags G hG =
      s.marketTagTable G hG := by
  rw [s.descriptorProductTags_eq_marketNumericTagTable G hG,
    s.marketNumericTagTable_eq_marketTagTable G hG]

theorem descriptorProductTags_length :
    (s.descriptorProductTags G hG).length =
      s.marketSize G * s.marketSize G := by
  rw [s.descriptorProductTags_eq_marketTagTable G hG]
  exact s.marketTagTable_length G hG

theorem descriptorProductTags_bounded :
    ∀ tag ∈ s.descriptorProductTags G hG, tag ≤ 2 := by
  rw [s.descriptorProductTags_eq_marketTagTable G hG]
  exact s.marketTagTable_bounded G hG

theorem descriptorProductTags_words_eq_public :
    MarketTagTableWriterRAM.tagTableBitWords
      (s.descriptorProductTags G hG) =
      LiteralBitEmitterRAM.bitWords
        (FairDivision.FE.rationalTableBits
          (s.marketValueFinOffset G hG)) := by
  rw [s.descriptorProductTags_eq_marketTagTable G hG]
  exact s.marketTagTable_words_eq_public G hG

end ThresholdMarketScale
end FairDivision.FE.Hardness
