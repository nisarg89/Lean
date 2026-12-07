import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketDescriptorExactBlockOrder
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalDescriptorBlocks
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalShortCommitRAM

/-!
# Vertex-block fields are the semantic five descriptor arrays

The graph-to-market RAM producer fills `market.short.*` by traversing
vertices and copying each local block.  This module closes the exact
representation boundary: those five produced block-word lists are the
same five short fields consumed by `commitGlobalDescriptors` and the
rectangular market-word writer.  Source staged under the zero-build
instruction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- All five field-list equalities, with no market-specific order premise. -/
theorem globalBlockFields_eq_semanticFields :
    s.buyerKindBlocksWords G = s.buyerKindWords G ∧
    s.buyerOwnerBlocksWords G = s.buyerOwnerWords G ∧
    s.buyerTargetBlocksWords G = s.buyerTargetWords G ∧
    s.goodKindBlocksWords G = s.goodKindWords G hG ∧
    s.goodOwnerBlocksWords G = s.goodOwnerWords G hG := by
  have hb := s.buyerDescriptorTable_eq_buyerDescriptorsByBlocks G
  have hg := s.goodDescriptorTable_eq_goodDescriptorsByBlocks G hG
  exact ⟨
    s.buyerKindBlocksWords_eq_semantic G hb,
    s.buyerOwnerBlocksWords_eq_semantic G hb,
    s.buyerTargetBlocksWords_eq_semantic G hb,
    s.goodKindBlocksWords_eq_semantic G hG hg,
    s.goodOwnerBlocksWords_eq_semantic G hG hg⟩

/-- The exact array postcondition of the vertex-block producer, before
interpreting its fields as semantic market descriptors. -/
def BlockShortDescriptorArrays (σ : Env) : Prop :=
  σ.arrs "market.short.buyerKind" = s.buyerKindBlocksWords G ∧
  σ.arrs "market.short.buyerOwner" = s.buyerOwnerBlocksWords G ∧
  σ.arrs "market.short.buyerTarget" = s.buyerTargetBlocksWords G ∧
  σ.arrs "market.short.goodKind" = s.goodKindBlocksWords G ∧
  σ.arrs "market.short.goodOwner" = s.goodOwnerBlocksWords G

/-- The producer's five concrete block arrays are exactly the semantic
short-array contract expected by the existing five-field writer. -/
theorem blockShortDescriptorArrays_iff_globalShort
    (σ : Env) :
    s.BlockShortDescriptorArrays G σ ↔
      s.GlobalShortDescriptorArrays G hG σ := by
  rcases s.globalBlockFields_eq_semanticFields G hG with
    ⟨hbk, hbo, hbt, hgk, hgo⟩
  simp only [BlockShortDescriptorArrays,
    GlobalShortDescriptorArrays,
    hbk, hbo, hbt, hgk, hgo, iff_self]

/-- Source-level handoff to the charged five-array copy program. -/
theorem blockShortDescriptorArrays_to_commitPre
    (σ : Env)
    (hblocks : s.BlockShortDescriptorArrays G σ)
    (hlengths : s.ShortDestinationLengths G σ)
    (hcount : σ.vars "copy.count" = s.marketSize G) :
    s.GlobalShortDescriptorArrays G hG σ ∧
      s.ShortDestinationLengths G σ ∧
      σ.vars "copy.count" = s.marketSize G :=
  ⟨(s.blockShortDescriptorArrays_iff_globalShort G hG σ).mp hblocks,
    hlengths, hcount⟩

include hG in
/-- The producer's five block lists each have exactly one word per
market buyer or good. -/
theorem globalBlockFields_lengths :
    (s.buyerKindBlocksWords G).length = s.marketSize G ∧
    (s.buyerOwnerBlocksWords G).length = s.marketSize G ∧
    (s.buyerTargetBlocksWords G).length = s.marketSize G ∧
    (s.goodKindBlocksWords G).length = s.marketSize G ∧
    (s.goodOwnerBlocksWords G).length = s.marketSize G := by
  rcases s.globalBlockFields_eq_semanticFields G hG with
    ⟨hbk, hbo, hbt, hgk, hgo⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hbk]
    exact s.buyerKindWords_length G
  · rw [hbo]
    exact s.buyerOwnerWords_length G
  · rw [hbt]
    exact s.buyerTargetWords_length G
  · rw [hgk]
    exact s.goodKindWords_length G hG
  · rw [hgo]
    exact s.goodOwnerWords_length G hG

end ThresholdMarketScale
end FairDivision.FE.Hardness
