import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockPrefixNamedRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketPrefixArrayBridge

/-!
# Costed buyer and listed-good block-prefix producers

The same named prefix-sum wrapper is instantiated with the graph-derived
buyer local list and listed-good local list.  Its outputs are the exact
block-start arrays used by the market role selector.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketBlockPrefixNamedRAM MarketBlockPrefixWords

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Save all buyer-block starts. -/
def buildBuyerPrefixes : Com :=
  buildNamedPrefixes
    "market.buyerLocal" "market.buyerPrefix"

theorem buildBuyerPrefixes_spec
    (B : ℕ) (hnB : n + 1 < B)
    (hmarketB : s.marketSize G < B) :
    Spec B
      (fun σ =>
        σ.vars "market.count" = n ∧
        σ.arrs "market.buyerLocal" =
          s.buyerLocalWords (n := n)
            (graphInDegreeWords G) (graphOutDegreeWords G) ∧
        (σ.arrs "market.local").length = n ∧
        (σ.arrs "market.prefix").length = n + 1 ∧
        (σ.arrs "market.buyerPrefix").length = n + 1)
      (buildBuyerPrefixes)
      (fun σ τ =>
        τ.arrs "market.buyerPrefix" =
          s.buyerBlockPrefixWords G ∧
        τ.arrs "market.local" =
          s.buyerLocalWords (n := n)
            (graphInDegreeWords G) (graphOutDegreeWords G) ∧
        τ.arrs "market.prefix" =
          s.buyerBlockPrefixWords G ∧
        τ.vars "market.count" = n ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (2 + (12 * n + 6) + (16 * n + 11) +
        4 + (12 * (n + 1) + 6)) := by
  have hTotal :=
    s.buyerLocalWords_total_bounded G B hmarketB
  simpa [buildBuyerPrefixes,
    buyerBlockPrefixWords, s.buyerLocalWords_length]
    using (buildNamedPrefixes_spec
      "market.buyerLocal" "market.buyerPrefix"
      (by decide) (by decide) (by decide)
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
      B (by simpa [s.buyerLocalWords_length] using hnB)
      hTotal)

/-- Save all listed-good block starts. -/
def buildGoodPrefixes : Com :=
  buildNamedPrefixes
    "market.goodLocal" "market.goodPrefix"

include hG in
theorem buildGoodPrefixes_spec
    (B : ℕ) (hnB : n + 1 < B)
    (hmarketB : s.marketSize G < B) :
    Spec B
      (fun σ =>
        σ.vars "market.count" = n ∧
        σ.arrs "market.goodLocal" =
          s.goodLocalWords (n := n) (graphOutDegreeWords G) ∧
        (σ.arrs "market.local").length = n ∧
        (σ.arrs "market.prefix").length = n + 1 ∧
        (σ.arrs "market.goodPrefix").length = n + 1)
      (buildGoodPrefixes)
      (fun σ τ =>
        τ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        τ.arrs "market.local" =
          s.goodLocalWords (n := n) (graphOutDegreeWords G) ∧
        τ.arrs "market.prefix" =
          s.goodBlockPrefixWords G ∧
        τ.vars "market.count" = n ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (2 + (12 * n + 6) + (16 * n + 11) +
        4 + (12 * (n + 1) + 6)) := by
  have hTotal :=
    s.goodLocalWords_total_bounded G hG B hmarketB
  simpa [buildGoodPrefixes,
    goodBlockPrefixWords, s.goodLocalWords_length]
    using (buildNamedPrefixes_spec
      "market.goodLocal" "market.goodPrefix"
      (by decide) (by decide) (by decide)
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))
      B (by simpa [s.goodLocalWords_length] using hnB)
      hTotal)

end ThresholdMarketScale
end FairDivision.FE.Hardness
