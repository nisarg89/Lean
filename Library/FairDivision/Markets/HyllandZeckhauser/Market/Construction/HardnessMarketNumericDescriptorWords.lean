import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatDescriptorArrays
import Mathlib.Tactic

/-!
# Market role words before rectangular expansion

A costed serializer can first materialize one five-field descriptor per
buyer or good.  The existing flat cell arrays are the rectangular
expansion of these shorter arrays.  These identities specify the
producer's two passes without duplicating the already certified
six-case tag decision tree.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketNumericDecision

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Three buyer and two good arrays, in market order. -/
def buyerKindWords : List ℕ :=
  (s.buyerDescriptorTable G).map (·.kind)

def buyerOwnerWords : List ℕ :=
  (s.buyerDescriptorTable G).map (fun b => b.owner.val)

def buyerTargetWords : List ℕ :=
  (s.buyerDescriptorTable G).map (fun b => b.target.val)

def goodKindWords : List ℕ :=
  (s.goodDescriptorTable G hG).map (·.kind)

def goodOwnerWords : List ℕ :=
  (s.goodDescriptorTable G hG).map
    (fun g => goodOwnerWord g.owner)

theorem buyerKindWords_length :
    (s.buyerKindWords G).length = s.marketSize G := by
  simp [buyerKindWords, s.buyerDescriptorTable_length G]

theorem buyerOwnerWords_length :
    (s.buyerOwnerWords G).length = s.marketSize G := by
  simp [buyerOwnerWords, s.buyerDescriptorTable_length G]

theorem buyerTargetWords_length :
    (s.buyerTargetWords G).length = s.marketSize G := by
  simp [buyerTargetWords, s.buyerDescriptorTable_length G]

theorem goodKindWords_length :
    (s.goodKindWords G hG).length = s.marketSize G := by
  simp [goodKindWords, s.goodDescriptorTable_length G hG]

theorem goodOwnerWords_length :
    (s.goodOwnerWords G hG).length = s.marketSize G := by
  simp [goodOwnerWords, s.goodDescriptorTable_length G hG]

/-- A buyer field is repeated once for every good column. -/
theorem flatBuyerKindWords_eq_outer :
    s.flatBuyerKindWords G hG =
      (s.buyerDescriptorTable G).flatMap (fun b =>
        (s.goodDescriptorTable G hG).map
          (fun _ => b.kind)) := by
  simp [flatBuyerKindWords, flatDescriptorPairs,
    List.map_flatMap, List.map_map,
    Function.comp_def]

theorem flatBuyerOwnerWords_eq_outer :
    s.flatBuyerOwnerWords G hG =
      (s.buyerDescriptorTable G).flatMap (fun b =>
        (s.goodDescriptorTable G hG).map
          (fun _ => b.owner.val)) := by
  simp [flatBuyerOwnerWords, flatDescriptorPairs,
    List.map_flatMap, List.map_map,
    Function.comp_def]

theorem flatBuyerTargetWords_eq_outer :
    s.flatBuyerTargetWords G hG =
      (s.buyerDescriptorTable G).flatMap (fun b =>
        (s.goodDescriptorTable G hG).map
          (fun _ => b.target.val)) := by
  simp [flatBuyerTargetWords, flatDescriptorPairs,
    List.map_flatMap, List.map_map,
    Function.comp_def]

/-- Every row reuses the same good-kind words. -/
theorem flatGoodKindWords_eq_outer :
    s.flatGoodKindWords G hG =
      (s.buyerDescriptorTable G).flatMap (fun _ =>
        s.goodKindWords G hG) := by
  simp [flatGoodKindWords, flatDescriptorPairs,
    goodKindWords, List.map_flatMap, List.map_map,
    Function.comp_def]

/-- Every row likewise reuses the balancing-owner sentinel words. -/
theorem flatGoodOwnerWords_eq_outer :
    s.flatGoodOwnerWords G hG =
      (s.buyerDescriptorTable G).flatMap (fun _ =>
        s.goodOwnerWords G hG) := by
  simp [flatGoodOwnerWords, flatDescriptorPairs,
    goodOwnerWords, List.map_flatMap, List.map_map,
    Function.comp_def]

end ThresholdMarketScale
end FairDivision.FE.Hardness
