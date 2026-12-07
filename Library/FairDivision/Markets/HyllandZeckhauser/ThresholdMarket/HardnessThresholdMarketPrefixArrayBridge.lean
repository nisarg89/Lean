import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketLocalWords
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNumericPrefixes

/-!
# FE block-offset arrays agree with explicit finite market numbering

The costed prefix scan's outputs are the global starts of every
source-vertex buyer and listed-good block.  This is the semantic bridge
used by the later fixed role and wire-neighbor selectors.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketBlockPrefixWords

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)

/-- Buyer block starts, including the final market dimension. -/
def buyerBlockPrefixWords : List ℕ :=
  prefixWords
    (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))

/-- Listed-good block starts, including their final total. -/
def goodBlockPrefixWords : List ℕ :=
  prefixWords
    (s.goodLocalWords (n := n) (graphOutDegreeWords G))

theorem buyerBlockPrefixWords_length :
    (s.buyerBlockPrefixWords G).length = n + 1 := by
  simp [buyerBlockPrefixWords, prefixWords_length,
    s.buyerLocalWords_length]

theorem goodBlockPrefixWords_length :
    (s.goodBlockPrefixWords G).length = n + 1 := by
  simp [goodBlockPrefixWords, prefixWords_length,
    s.goodLocalWords_length]

theorem buyerBlockPrefixWords_at
    (v : Fin n) :
    (s.buyerBlockPrefixWords G).getD v.val 0 =
      s.numericBuyerPrefix
        (graphInDegreeWords G) (graphOutDegreeWords G)
        v.val := by
  have hv : v.val < (s.buyerBlockPrefixWords G).length := by
    simpa [s.buyerBlockPrefixWords_length G] using
      (show v.val < n + 1 by omega)
  rw [List.getD_eq_getElem _ _ hv]
  have hval := prefixWords_at
    (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))
    ⟨v.val, by simpa [s.buyerLocalWords_length] using
      (show v.val < n + 1 by omega)⟩
  simpa [buyerBlockPrefixWords,
    s.buyerLocalPrefix_eq_numericPrefix (n := n) _ _ v.val v.isLt.le] using hval

theorem goodBlockPrefixWords_at
    (v : Fin n) :
    (s.goodBlockPrefixWords G).getD v.val 0 =
      s.numericGoodPrefix
        (graphOutDegreeWords G) v.val := by
  have hv : v.val < (s.goodBlockPrefixWords G).length := by
    simpa [s.goodBlockPrefixWords_length G] using
      (show v.val < n + 1 by omega)
  rw [List.getD_eq_getElem _ _ hv]
  have hval := prefixWords_at
    (s.goodLocalWords (n := n) (graphOutDegreeWords G))
    ⟨v.val, by simpa [s.goodLocalWords_length] using
      (show v.val < n + 1 by omega)⟩
  simpa [goodBlockPrefixWords,
    s.goodLocalPrefix_eq_numericPrefix (n := n) _ v.val v.isLt.le] using hval

theorem buyerOffsetEquiv_eq_prefixArray
    (v : Fin n) (b : s.LocalBuyer G v) :
    ((s.buyerOffsetEquiv G) ⟨v, b⟩ : ℕ) =
      (s.buyerBlockPrefixWords G).getD v.val 0 +
        ((s.localBuyerOffsetEquiv G v) b : ℕ) := by
  rw [s.buyerOffsetEquiv_eq_numericPrefix G v b,
    s.buyerBlockPrefixWords_at G v]

theorem listedGoodOffsetEquiv_eq_prefixArray
    (v : Fin n) (g : s.LocalListedGood G v) :
    ((s.listedGoodOffsetEquiv G) ⟨v, g⟩ : ℕ) =
      (s.goodBlockPrefixWords G).getD v.val 0 +
        ((s.localGoodOffsetEquiv G v) g : ℕ) := by
  rw [s.listedGoodOffsetEquiv_eq_numericPrefix G v g,
    s.goodBlockPrefixWords_at G v]

end ThresholdMarketScale
end FairDivision.FE.Hardness
