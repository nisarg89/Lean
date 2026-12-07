import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketOffsetTable
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZRationalGroupMinimumReindex
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdRationalPriceDecoder

/-!
# Executable rational group-minimum price decoder for prefix-block markets

The high-good minimum is a finite `inf'` over the explicit offset-indexed
role tag. The equality below identifies it with the manuscript's original
semantic price formula after pulling the answer prices back through the
good-index permutation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Role tag at the explicit prefix-block good index. -/
def marketGoodGroupTagOffset (hG : G.IsAdmissible)
    (j : Fin (s.marketSize G)) : GoodRole n :=
  s.goodRole G ((s.goodOffsetEquiv G hG).symm j)

/-- Rational minimum price among all offset-indexed high goods at `v`. -/
def highGroupMinimumPriceOffsetRat (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) : ℚ :=
  hzGroupMinimumPriceRatFinset
    (s.marketGoodGroupTagOffset G hG) p
    ((s.goodOffsetEquiv G hG) (s.highGoodRepresentative G v))

/-- The offset role tag is the semantic role tag transported by the good
permutation. -/
theorem marketGoodGroupTagOffset_eq_reindex
    (hG : G.IsAdmissible) (j : Fin (s.marketSize G)) :
    s.marketGoodGroupTagOffset G hG j =
      s.marketGoodGroupTag G hG
        ((s.goodOffsetPermutation G hG).symm j) := by
  simp [marketGoodGroupTagOffset, marketGoodGroupTag,
    goodOffsetPermutation]

/-- The direct rational scan equals the manuscript's rational group price
when semantic prices are obtained by pulling back offset prices. -/
theorem highGroupMinimumPriceOffsetRat_eq_semantic
    (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    s.highGroupMinimumPriceOffsetRat G hG p v =
      s.highGroupMinimumPriceRat G hG
        (fun g => p ((s.goodOffsetPermutation G hG) g)) v := by
  let e := s.goodOffsetPermutation G hG
  have htag : s.marketGoodGroupTagOffset G hG =
      (fun j => s.marketGoodGroupTag G hG (e.symm j)) := by
    funext j
    exact s.marketGoodGroupTagOffset_eq_reindex G hG j
  have hrep :
      (s.goodOffsetEquiv G hG) (s.highGoodRepresentative G v) =
        e ((s.goodEquivFin G hG) (s.highGoodRepresentative G v)) := by
    simp [e, goodOffsetPermutation]
  unfold highGroupMinimumPriceOffsetRat highGroupMinimumPriceRat
  rw [htag, hrep]
  exact hzGroupMinimumPriceRatFinset_reindex e
    (s.marketGoodGroupTag G hG) p
    ((s.goodEquivFin G hG) (s.highGoodRepresentative G v))

/-- Direct rational threshold coordinate for an offset-indexed price word. -/
def decodeThresholdOffsetRat (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) : ℚ :=
  clipUnitRat ((s.highGroupMinimumPriceOffsetRat G hG p v -
    s.lowerEndpoint) / (s.upperEndpoint - s.lowerEndpoint))

/-- The direct coordinate equals the manuscript's decoder exactly. -/
theorem decodeThresholdOffsetRat_eq_semantic
    (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    s.decodeThresholdOffsetRat G hG p v =
      s.decodeThresholdRat G hG
        (fun g => p ((s.goodOffsetPermutation G hG) g)) v := by
  simp [decodeThresholdOffsetRat, decodeThresholdRat,
    s.highGroupMinimumPriceOffsetRat_eq_semantic G hG p v]

end ThresholdMarketScale
end FairDivision.FE.Hardness
