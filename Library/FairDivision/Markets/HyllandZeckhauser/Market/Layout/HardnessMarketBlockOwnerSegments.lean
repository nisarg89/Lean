import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockDescriptorWords
import Mathlib.Tactic

/-!
# Whole-block owner fields

Each listed-good block and each buyer block has one graph owner across
all its roles.  The costed field writer may fill the whole block in a
single pass after the local population count is known.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketNumericDecision

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

theorem goodBlockOwner_at
    (i : Fin (s.listedGoodsAt
      (G.outNeighbors v).card)) :
    ((s.goodBlockDescriptors G v).map
      (fun d => goodOwnerWord d.owner))[i.val]'(by
        simpa [List.length_map,
          s.goodBlockDescriptors_length G v]
          using i.isLt) = v.val := by
  have hIndex : i.val <
      ((s.goodBlockDescriptors G v).map
        (fun d => goodOwnerWord d.owner)).length := by
    simpa only [List.length_map, s.goodBlockDescriptors_length G v] using i.isLt
  calc
    _ = ((s.goodBlockDescriptors G v).map
          (fun d => goodOwnerWord d.owner)).getD i.val 0 :=
      (List.getD_eq_getElem _ 0 hIndex).symm
    _ = (List.replicate (s.listedGoodsAt (G.outNeighbors v).card)
          v.val).getD i.val 0 :=
      congrArg (fun xs : List ℕ => xs.getD i.val 0) (s.goodBlockOwners G v)
    _ = v.val := List.getD_replicate v.val i.isLt

theorem buyerBlockOwner_at
    (i : Fin (s.listedBuyersAt
      (G.inNeighbors v).card
      (G.outNeighbors v).card)) :
    ((s.buyerBlockDescriptors G v).map
      (fun d => d.owner.val))[i.val]'(by
        simpa [List.length_map,
          s.buyerBlockDescriptors_length G v]
          using i.isLt) = v.val := by
  have hIndex : i.val <
      ((s.buyerBlockDescriptors G v).map (fun d => d.owner.val)).length := by
    simpa only [List.length_map, s.buyerBlockDescriptors_length G v] using i.isLt
  calc
    _ = ((s.buyerBlockDescriptors G v).map
          (fun d => d.owner.val)).getD i.val 0 :=
      (List.getD_eq_getElem _ 0 hIndex).symm
    _ = (List.replicate (s.listedBuyersAt (G.inNeighbors v).card
          (G.outNeighbors v).card) v.val).getD i.val 0 :=
      congrArg (fun xs : List ℕ => xs.getD i.val 0) (s.buyerBlockOwners G v)
    _ = v.val := List.getD_replicate v.val i.isLt

end ThresholdMarketScale
end FairDivision.FE.Hardness
