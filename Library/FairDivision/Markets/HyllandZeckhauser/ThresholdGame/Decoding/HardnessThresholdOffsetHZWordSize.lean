import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetHZWordTransform
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketWordSize

/-!
# Output size of the deterministic threshold-market word transform

The prefix-block table uses the same fixed three-value alphabet and square
market dimension as the semantic table. The graph-word dimension guard
therefore gives a quadratic bound even on malformed input words.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Total quadratic output-bit bound for the deterministic market writer. -/
theorem thresholdGraphWordToOffsetHZMarketWord_length_le_quadratic_total
    (s : ThresholdMarketScale) (graphWord : List Bool) :
    let L := graphWord.length
    let B := s.perVertexBuyerBound
    (thresholdGraphWordToOffsetHZMarketWord s graphWord).length ≤
      4 * (L * B) + 2 +
        ((L * B) * (L * B)) *
          threeValueEntryBitBudget := by
  classical
  dsimp only
  let L := graphWord.length
  let B := s.perVertexBuyerBound
  cases hdecode : decodeThresholdGraphPrefix graphWord with
  | none =>
      simp [thresholdGraphWordToOffsetHZMarketWord, hdecode]
  | some packed =>
      rcases packed with ⟨n, G, tail⟩
      cases tail with
      | cons b rest =>
          simp [thresholdGraphWordToOffsetHZMarketWord, hdecode]
      | nil =>
          by_cases hG : G.IsAdmissible
          · by_cases hn : n ≤ L
            · let A := s.marketSize G
              have hmarket : A ≤ n * B :=
                s.marketSize_le_linear G hG
              have hA : A ≤ L * B :=
                hmarket.trans (Nat.mul_le_mul_right B hn)
              have hsize : Nat.size A ≤ A :=
                Nat.size_le.2 A.lt_two_pow_self
              have hsq : A * A ≤ (L * B) * (L * B) :=
                Nat.mul_le_mul hA hA
              have hsqCost : A * A * threeValueEntryBitBudget ≤
                  ((L * B) * (L * B)) *
                    threeValueEntryBitBudget :=
                Nat.mul_le_mul_right _ hsq
              have hword := threeValueMarketWord_length_le
                (s.marketValueFinOffset G hG)
                (s.marketValueFinOffset_threeValues G hG)
              have hn' : n ≤ graphWord.length := hn
              simpa only [thresholdGraphWordToOffsetHZMarketWord,
                hdecode, dif_pos hG, if_pos hn'] using
                hword.trans (Nat.add_le_add
                  (Nat.add_le_add_right
                    (Nat.mul_le_mul_left 4 (hsize.trans hA)) 2) hsqCost)
            · have hn' : ¬ n ≤ graphWord.length := hn
              simp only [thresholdGraphWordToOffsetHZMarketWord,
                hdecode, dif_pos hG, if_neg hn', List.length_nil,
                Nat.zero_le]
          · simp [thresholdGraphWordToOffsetHZMarketWord,
              hdecode, hG]

end FairDivision.FE.Hardness
