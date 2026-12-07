import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketReferenceClass
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketClassI
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketClassII
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketClassIII

/-!
# Complete finite source-class coverage for the threshold market

Every buyer in the tagged construction is a lower link, upper buyer, floor
buyer, wire buyer, or one of two reference anchors. The six exhaustive
constructors map to the four FE source-class promises. This is a mathematical
square-indexed statement; the executable market writer is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The explicit three-value threshold market satisfies the FE paper's
four-way source-class promise. -/
theorem marketValueFin_sourceClassCovered (hG : G.IsAdmissible) :
    SourceClassCovered (s.marketValueFin G hG) := by
  intro i
  have hcases (b : s.ListedBuyer G) :
      SourceReferenceClass (s.marketValueFin G hG)
          ((s.buyerEquivFin G) b) ∨
        SourceClassI (s.marketValueFin G hG)
          ((s.buyerEquivFin G) b) ∨
        SourceClassII (s.marketValueFin G hG)
          ((s.buyerEquivFin G) b) ∨
        SourceClassIII (s.marketValueFin G hG)
          ((s.buyerEquivFin G) b) := by
    rcases b with ⟨v, t⟩
    rcases t with a | t
    · exact Or.inr (Or.inr (Or.inl
        (s.lowerBuyer_sourceClassII G hG v a)))
    rcases t with a | t
    · exact Or.inr (Or.inr (Or.inr
        (s.upperBuyer_sourceClassIII G hG v a)))
    rcases t with a | t
    · exact Or.inr (Or.inl
        (s.floorBuyer_sourceClassI G hG v a))
    rcases t with p | t
    · exact Or.inr (Or.inr (Or.inr
        (s.wireBuyer_sourceClassIII G hG v p.2 p.1)))
    rcases t with a | a
    · exact Or.inl (s.floorAnchor_sourceReferenceClass G hG v a)
    · exact Or.inl (s.upperAnchor_sourceReferenceClass G hG v a)
  simpa only [(s.buyerEquivFin G).apply_symm_apply] using
    hcases ((s.buyerEquivFin G).symm i)

end ThresholdMarketScale
end FairDivision.FE.Hardness
