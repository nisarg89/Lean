import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatWordLoopRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatWordQuotientBridge
import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatArrayRepresentation
import Mathlib.Tactic

/-!
# Five rectangular market descriptor fields

The threshold-market writer first constructs one descriptor per buyer and
good.  This fixed IMP+ sequence expands the three buyer words by rows and
the two good words by columns.  The resulting five arrays are exactly the
input representation of the existing numeric market-tag producer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketFlatSourceIndexRAM MarketFlatWordLoopRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- The five short descriptor arrays in market order. -/
def ShortDescriptorArrays (σ : Env) : Prop :=
  σ.arrs "descriptor.buyerKind" = s.buyerKindWords G ∧
  σ.arrs "descriptor.buyerOwner" = s.buyerOwnerWords G ∧
  σ.arrs "descriptor.buyerTarget" = s.buyerTargetWords G ∧
  σ.arrs "descriptor.goodKind" = s.goodKindWords G hG ∧
  σ.arrs "descriptor.goodOwner" = s.goodOwnerWords G hG

def FlatDescriptorLengths (σ : Env) : Prop :=
  (σ.arrs "cells.buyer.kind").length =
    s.marketSize G * s.marketSize G ∧
  (σ.arrs "cells.buyer.owner").length =
    s.marketSize G * s.marketSize G ∧
  (σ.arrs "cells.buyer.target").length =
    s.marketSize G * s.marketSize G ∧
  (σ.arrs "cells.good.kind").length =
    s.marketSize G * s.marketSize G ∧
  (σ.arrs "cells.good.owner").length =
    s.marketSize G * s.marketSize G

/-- Five charged traversals of the same rectangular cell range. -/
def expandMarketDescriptors : Com :=
  .seq (expandWordArray .row
    "descriptor.buyerKind" "cells.buyer.kind")
    (.seq (expandWordArray .row
      "descriptor.buyerOwner" "cells.buyer.owner")
      (.seq (expandWordArray .row
        "descriptor.buyerTarget" "cells.buyer.target")
        (.seq (expandWordArray .column
          "descriptor.goodKind" "cells.good.kind")
          (expandWordArray .column
            "descriptor.goodOwner" "cells.good.owner"))))

def expansionCost (N : ℕ) : ℕ :=
  3 * ((((11 + (sourceIndexExpr .row).size) + 4) *
    (N * N)) + 6) +
  2 * ((((11 + (sourceIndexExpr .column).size) + 4) *
    (N * N)) + 6)

theorem expandMarketDescriptors_spec
    (B : ℕ)
    (hNB : s.marketSize G * s.marketSize G < B)
    (hbuyerKind : ∀ w ∈ s.buyerKindWords G, w < B)
    (hbuyerOwner : ∀ w ∈ s.buyerOwnerWords G, w < B)
    (hbuyerTarget : ∀ w ∈ s.buyerTargetWords G, w < B)
    (hgoodKind : ∀ w ∈ s.goodKindWords G hG, w < B)
    (hgoodOwner : ∀ w ∈ s.goodOwnerWords G hG, w < B) :
    Spec B
      (fun σ =>
        s.ShortDescriptorArrays G hG σ ∧
        s.FlatDescriptorLengths G σ ∧
        σ.vars "market.size" = s.marketSize G ∧
        σ.vars "market.count" =
          s.marketSize G * s.marketSize G)
      expandMarketDescriptors
      (fun σ τ =>
        s.FlatDescriptorArrays G hG τ ∧
        s.ShortDescriptorArrays G hG τ ∧
        τ.vars "market.size" = s.marketSize G ∧
        τ.vars "market.count" =
          s.marketSize G * s.marketSize G ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (expansionCost (s.marketSize G)) := by
  let N := s.marketSize G
  let C : Axis → ℕ := fun a =>
    (((11 + (sourceIndexExpr a).size) + 4) *
      (N * N) + 6)
  intro σ ⟨⟨hbk, hbo, hbt, hgk, hgo⟩,
    ⟨hlbk, hlbo, hlbt, hlgk, hlgo⟩,
    hsize, hcount⟩
  obtain ⟨σ₁, hr₁, hflatBK, hbk₁,
    hsize₁, hcount₁, hin₁, hout₁⟩ :=
    (expandWordArray_spec .row
      "descriptor.buyerKind" "cells.buyer.kind"
      (by decide) (s.buyerKindWords G) N B
      (s.buyerKindWords_length G) hNB hbuyerKind)
      σ ⟨hbk, hlbk, hsize, hcount⟩
  have hbo₁ : σ₁.arrs "descriptor.buyerOwner" =
      s.buyerOwnerWords G := by
    rw [hr₁.frame_arr "descriptor.buyerOwner" (by decide)]
    exact hbo
  have hlenBO₁ : (σ₁.arrs "cells.buyer.owner").length =
      N * N := by
    rw [hr₁.frame_arr "cells.buyer.owner" (by decide)]
    exact hlbo
  obtain ⟨σ₂, hr₂, hflatBO, hbo₂,
    hsize₂, hcount₂, hin₂, hout₂⟩ :=
    (expandWordArray_spec .row
      "descriptor.buyerOwner" "cells.buyer.owner"
      (by decide) (s.buyerOwnerWords G) N B
      (s.buyerOwnerWords_length G) hNB hbuyerOwner)
      σ₁ ⟨hbo₁, hlenBO₁, hsize₁, hcount₁⟩
  have hbt₂ : σ₂.arrs "descriptor.buyerTarget" =
      s.buyerTargetWords G := by
    rw [hr₂.frame_arr "descriptor.buyerTarget" (by decide)]
    rw [hr₁.frame_arr "descriptor.buyerTarget" (by decide)]
    exact hbt
  have hlenBT₂ : (σ₂.arrs "cells.buyer.target").length =
      N * N := by
    rw [hr₂.frame_arr "cells.buyer.target" (by decide)]
    rw [hr₁.frame_arr "cells.buyer.target" (by decide)]
    exact hlbt
  obtain ⟨σ₃, hr₃, hflatBT, hbt₃,
    hsize₃, hcount₃, hin₃, hout₃⟩ :=
    (expandWordArray_spec .row
      "descriptor.buyerTarget" "cells.buyer.target"
      (by decide) (s.buyerTargetWords G) N B
      (s.buyerTargetWords_length G) hNB hbuyerTarget)
      σ₂ ⟨hbt₂, hlenBT₂, hsize₂, hcount₂⟩
  have hgk₃ : σ₃.arrs "descriptor.goodKind" =
      s.goodKindWords G hG := by
    rw [hr₃.frame_arr "descriptor.goodKind" (by decide)]
    rw [hr₂.frame_arr "descriptor.goodKind" (by decide)]
    rw [hr₁.frame_arr "descriptor.goodKind" (by decide)]
    exact hgk
  have hlenGK₃ : (σ₃.arrs "cells.good.kind").length =
      N * N := by
    rw [hr₃.frame_arr "cells.good.kind" (by decide)]
    rw [hr₂.frame_arr "cells.good.kind" (by decide)]
    rw [hr₁.frame_arr "cells.good.kind" (by decide)]
    exact hlgk
  obtain ⟨σ₄, hr₄, hflatGK, hgk₄,
    hsize₄, hcount₄, hin₄, hout₄⟩ :=
    (expandWordArray_spec .column
      "descriptor.goodKind" "cells.good.kind"
      (by decide) (s.goodKindWords G hG) N B
      (s.goodKindWords_length G hG) hNB hgoodKind)
      σ₃ ⟨hgk₃, hlenGK₃, hsize₃, hcount₃⟩
  have hgo₄ : σ₄.arrs "descriptor.goodOwner" =
      s.goodOwnerWords G hG := by
    rw [hr₄.frame_arr "descriptor.goodOwner" (by decide)]
    rw [hr₃.frame_arr "descriptor.goodOwner" (by decide)]
    rw [hr₂.frame_arr "descriptor.goodOwner" (by decide)]
    rw [hr₁.frame_arr "descriptor.goodOwner" (by decide)]
    exact hgo
  have hlenGO₄ : (σ₄.arrs "cells.good.owner").length =
      N * N := by
    rw [hr₄.frame_arr "cells.good.owner" (by decide)]
    rw [hr₃.frame_arr "cells.good.owner" (by decide)]
    rw [hr₂.frame_arr "cells.good.owner" (by decide)]
    rw [hr₁.frame_arr "cells.good.owner" (by decide)]
    exact hlgo
  obtain ⟨τ, hr₅, hflatGO, hgo₅,
    hsize₅, hcount₅, hin₅, hout₅⟩ :=
    (expandWordArray_spec .column
      "descriptor.goodOwner" "cells.good.owner"
      (by decide) (s.goodOwnerWords G hG) N B
      (s.goodOwnerWords_length G hG) hNB hgoodOwner)
      σ₄ ⟨hgo₄, hlenGO₄, hsize₄, hcount₄⟩
  have hflatBKτ : τ.arrs "cells.buyer.kind" =
      s.flatBuyerKindWords G hG := by
    rw [hr₅.frame_arr "cells.buyer.kind" (by decide)]
    rw [hr₄.frame_arr "cells.buyer.kind" (by decide)]
    rw [hr₃.frame_arr "cells.buyer.kind" (by decide)]
    rw [hr₂.frame_arr "cells.buyer.kind" (by decide)]
    simpa [N,Axis.targetWords,s.flatBuyerKindWords_eq_rowWords G hG] using hflatBK
  have hflatBOτ : τ.arrs "cells.buyer.owner" =
      s.flatBuyerOwnerWords G hG := by
    rw [hr₅.frame_arr "cells.buyer.owner" (by decide)]
    rw [hr₄.frame_arr "cells.buyer.owner" (by decide)]
    rw [hr₃.frame_arr "cells.buyer.owner" (by decide)]
    simpa [N,Axis.targetWords,s.flatBuyerOwnerWords_eq_rowWords G hG] using hflatBO
  have hflatBTτ : τ.arrs "cells.buyer.target" =
      s.flatBuyerTargetWords G hG := by
    rw [hr₅.frame_arr "cells.buyer.target" (by decide)]
    rw [hr₄.frame_arr "cells.buyer.target" (by decide)]
    simpa [N,Axis.targetWords,s.flatBuyerTargetWords_eq_rowWords G hG] using hflatBT
  have hflatGKτ : τ.arrs "cells.good.kind" =
      s.flatGoodKindWords G hG := by
    rw [hr₅.frame_arr "cells.good.kind" (by decide)]
    simpa [N,Axis.targetWords,s.flatGoodKindWords_eq_columnWords G hG] using hflatGK
  have hflatGOτ : τ.arrs "cells.good.owner" =
      s.flatGoodOwnerWords G hG := by
    simpa [N,Axis.targetWords,s.flatGoodOwnerWords_eq_columnWords G hG] using hflatGO
  have hshortτ : s.ShortDescriptorArrays G hG τ := by
    refine ⟨?_, ?_, ?_, ?_, hgo₅⟩
    · rw [hr₅.frame_arr "descriptor.buyerKind" (by decide)]
      rw [hr₄.frame_arr "descriptor.buyerKind" (by decide)]
      rw [hr₃.frame_arr "descriptor.buyerKind" (by decide)]
      rw [hr₂.frame_arr "descriptor.buyerKind" (by decide)]
      exact hbk₁
    · rw [hr₅.frame_arr "descriptor.buyerOwner" (by decide)]
      rw [hr₄.frame_arr "descriptor.buyerOwner" (by decide)]
      rw [hr₃.frame_arr "descriptor.buyerOwner" (by decide)]
      exact hbo₂
    · rw [hr₅.frame_arr "descriptor.buyerTarget" (by decide)]
      rw [hr₄.frame_arr "descriptor.buyerTarget" (by decide)]
      exact hbt₃
    · rw [hr₅.frame_arr "descriptor.goodKind" (by decide)]
      exact hgk₄
  refine ⟨τ, ?_,
    ⟨hflatBKτ, hflatBOτ, hflatBTτ,
      hflatGKτ, hflatGOτ⟩,
    hshortτ, hsize₅, hcount₅, ?_, ?_⟩
  · unfold expandMarketDescriptors
    convert ((hr₁.seq (hr₂.seq
        (hr₃.seq (hr₄.seq hr₅))))) using 1 <;> simp only [expansionCost,C,N] <;> ring
  · exact hin₅.trans (hin₄.trans
      (hin₃.trans (hin₂.trans hin₁)))
  · exact hout₅.trans (hout₄.trans
      (hout₃.trans (hout₂.trans hout₁)))

end ThresholdMarketScale
end FairDivision.FE.Hardness
