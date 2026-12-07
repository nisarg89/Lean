import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalVertexStepRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalFieldSegments
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalFieldSemanticBridge
import Mathlib.Tactic

/-!
# Uniform bounds for each market descriptor vertex pass

Every local field is a slice of a global field of market size. Hence
the five scratch prefixes fit in their common physical capacity, and
global word bounds imply the local word bounds used by the copier.
The per-vertex instruction allowance is the finite supremum of the
explicit costs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketSegmentCopyStepRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

theorem TargetSegment.localLength_le
    (target «local» : List ℕ) (base : ℕ)
    (h : TargetSegment target «local» base) :
    «local».length ≤ target.length := by
  have hle := h.1
  omega

theorem TargetSegment.localWords_bounded
    (target «local» : List ℕ) (base B : ℕ)
    (h : TargetSegment target «local» base)
    (hwords : ∀ w ∈ target, w < B) :
    ∀ w ∈ «local», w < B := by
  intro w hw
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  have hglobal : base + j < target.length := by
    have hle := h.1
    omega
  rw [← h.2 j hj hglobal]
  exact hwords _ (List.getElem_mem hglobal)

def marketVertexUniformCost : ℕ :=
  (Finset.univ : Finset (Fin n)).sup
    (fun v => s.writeAndCopyVertexCost G v + 4)

include hG in
theorem marketPerVertexBounds_of_global
    (B : ℕ)
    (hmarketB : s.marketSize G < B)
    (hwire : ∀ v : Fin n,
      s.wireMultiplicity * (G.outNeighbors v).card < B)
    (hbkWords : ∀ w ∈ s.buyerKindBlocksWords G, w < B)
    (hboWords : ∀ w ∈ s.buyerOwnerBlocksWords G, w < B)
    (hbtWords : ∀ w ∈ s.buyerTargetBlocksWords G, w < B)
    (hgkWords : ∀ w ∈ s.goodKindBlocksWords G, w < B)
    (hgoWords : ∀ w ∈ s.goodOwnerBlocksWords G, w < B) :
    s.MarketPerVertexBounds G B
      (s.marketVertexUniformCost G) := by
  rcases s.globalBlockFields_lengths G hG with
    ⟨hbkLength, hboLength, hbtLength,
      hgkLength, hgoLength⟩
  intro v
  have hbkSeg := s.buyerKindGlobal_segment G v
  have hboSeg := s.buyerOwnerGlobal_segment G v
  have hbtSeg := s.buyerTargetGlobal_segment G v
  have hgkSeg := s.goodKindGlobal_segment G v
  have hgoSeg := s.goodOwnerGlobal_segment G v
  have hbkCap :
      (s.buyerBlockKindWords G v).length ≤
        s.marketSize G := by
    rw [← hbkLength]
    exact TargetSegment.localLength_le _ _ _ hbkSeg
  have hboCap :
      (s.buyerBlockOwnerWords G v).length ≤
        s.marketSize G := by
    rw [← hboLength]
    exact TargetSegment.localLength_le _ _ _ hboSeg
  have hbtCap :
      (s.buyerBlockTargetWords G v).length ≤
        s.marketSize G := by
    rw [← hbtLength]
    exact TargetSegment.localLength_le _ _ _ hbtSeg
  have hgkCap :
      (s.goodBlockKindWords G v).length ≤
        s.marketSize G := by
    rw [← hgkLength]
    exact TargetSegment.localLength_le _ _ _ hgkSeg
  have hgoCap :
      (s.goodBlockOwnerWords G v).length ≤
        s.marketSize G := by
    rw [← hgoLength]
    exact TargetSegment.localLength_le _ _ _ hgoSeg
  refine ⟨hwire v,
    hbkCap.trans_lt hmarketB,
    hboCap.trans_lt hmarketB,
    hbtCap.trans_lt hmarketB,
    hgkCap.trans_lt hmarketB,
    hgoCap.trans_lt hmarketB,
    hbkCap, hboCap, hbtCap, hgkCap, hgoCap,
    TargetSegment.localWords_bounded _ _ _ B
      hbkSeg hbkWords,
    TargetSegment.localWords_bounded _ _ _ B
      hboSeg hboWords,
    TargetSegment.localWords_bounded _ _ _ B
      hbtSeg hbtWords,
    TargetSegment.localWords_bounded _ _ _ B
      hgkSeg hgkWords,
    TargetSegment.localWords_bounded _ _ _ B
      hgoSeg hgoWords, ?_⟩
  exact Finset.le_sup (s := (Finset.univ : Finset (Fin n)))
    (f := fun v => s.writeAndCopyVertexCost G v + 4) (Finset.mem_univ v)

end ThresholdMarketScale
end FairDivision.FE.Hardness
