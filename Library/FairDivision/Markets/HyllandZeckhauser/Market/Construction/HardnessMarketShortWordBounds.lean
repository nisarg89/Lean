import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatDescriptorBounds
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericDescriptorWords
import Mathlib.Tactic

/-!
# Bounded short market descriptor words

Role codes fit in six values; owner and target vertices fit below the
graph size; the balancing-good owner sentinel is the graph size.
These bounds remove five word hypotheses from the graph-to-market RAM
interface.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketNumericDecision

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

theorem buyerKindWords_bounded
    (B : ℕ) (hB6 : 6 < B) :
    ∀ w ∈ s.buyerKindWords G, w < B := by
  intro w hw
  obtain ⟨b, hb, rfl⟩ :=
    List.mem_map.mp (by simpa only [buyerKindWords] using hw)
  have hk := s.buyerDescriptorTable_kind_le G b hb
  omega

theorem buyerOwnerWords_bounded
    (B : ℕ) (hnB : n < B) :
    ∀ w ∈ s.buyerOwnerWords G, w < B := by
  intro w hw
  obtain ⟨b, _, rfl⟩ :=
    List.mem_map.mp (by simpa only [buyerOwnerWords] using hw)
  exact b.owner.isLt.trans hnB

theorem buyerTargetWords_bounded
    (B : ℕ) (hnB : n < B) :
    ∀ w ∈ s.buyerTargetWords G, w < B := by
  intro w hw
  obtain ⟨b, _, rfl⟩ :=
    List.mem_map.mp (by simpa only [buyerTargetWords] using hw)
  exact b.target.isLt.trans hnB

theorem goodKindWords_bounded
    (B : ℕ) (hB6 : 6 < B) :
    ∀ w ∈ s.goodKindWords G hG, w < B := by
  intro w hw
  obtain ⟨g, hg, rfl⟩ :=
    List.mem_map.mp (by simpa only [goodKindWords] using hw)
  have hk := s.goodDescriptorTable_kind_le G hG g hg
  omega

theorem goodOwnerWords_bounded
    (B : ℕ) (hnB : n < B) :
    ∀ w ∈ s.goodOwnerWords G hG, w < B := by
  intro w hw
  obtain ⟨g, _, rfl⟩ :=
    List.mem_map.mp (by simpa only [goodOwnerWords] using hw)
  exact (goodOwnerWord_le g.owner).trans_lt hnB

end ThresholdMarketScale
end FairDivision.FE.Hardness
