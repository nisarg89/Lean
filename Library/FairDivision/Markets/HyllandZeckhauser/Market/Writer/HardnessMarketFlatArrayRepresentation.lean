import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatCellRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatDescriptorArrays

/-!
# Represented input arrays for the FE market-tag producer

The costed cell program reads five arrays at a common flat index. This
leaf states that, when those arrays are the finite descriptor product of
the threshold market, every read is exactly the corresponding semantic
buyer-good pair.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketFlatDescriptorReaderRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def FlatDescriptorArrays (σ : Lax808846Proofs.Imp.Env) : Prop :=
  σ.arrs "cells.buyer.kind" = s.flatBuyerKindWords G hG ∧
  σ.arrs "cells.buyer.owner" = s.flatBuyerOwnerWords G hG ∧
  σ.arrs "cells.buyer.target" = s.flatBuyerTargetWords G hG ∧
  σ.arrs "cells.good.kind" = s.flatGoodKindWords G hG ∧
  σ.arrs "cells.good.owner" = s.flatGoodOwnerWords G hG

/-- The row-major descriptor arrays provide the five values expected by
the fixed IMP+ reader at every valid flat index. -/
theorem flatDescriptorArrayCell
    (σ : Lax808846Proofs.Imp.Env)
    (hσ : s.FlatDescriptorArrays G hG σ)
    (i : ℕ) (hi : i < (s.flatDescriptorPairs G hG).length) :
    let p := (s.flatDescriptorPairs G hG)[i]
    DescriptorArrayCell p.1 p.2 i σ := by
  rcases hσ with ⟨hbk, hbo, hbt, hgk, hgo⟩
  have hfields := s.flatDescriptorWords_at G hG ⟨i, hi⟩
  dsimp [DescriptorArrayCell]
  rw [hbk, hbo, hbt, hgk, hgo]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply List.getElem?_eq_some_iff.mpr
    exact ⟨by simpa [flatBuyerKindWords] using hi, hfields.1⟩
  · apply List.getElem?_eq_some_iff.mpr
    exact ⟨by simpa [flatBuyerOwnerWords] using hi, hfields.2.1⟩
  · apply List.getElem?_eq_some_iff.mpr
    exact ⟨by simpa [flatBuyerTargetWords] using hi, hfields.2.2.1⟩
  · apply List.getElem?_eq_some_iff.mpr
    exact ⟨by simpa [flatGoodKindWords] using hi, hfields.2.2.2.1⟩
  · apply List.getElem?_eq_some_iff.mpr
    exact ⟨by simpa [flatGoodOwnerWords] using hi, hfields.2.2.2.2⟩

/-- The semantic tag list of the represented descriptor pairs is the
market array expected by the public serializer. -/
theorem flatDescriptorArrayTarget :
    (s.flatDescriptorPairs G hG).map
      (fun p => numericMarketTag p.1 p.2) =
        s.marketTagTable G hG :=
  s.flatDescriptorPairs_tags_eq_marketTagTable G hG

end ThresholdMarketScale
end FairDivision.FE.Hardness
