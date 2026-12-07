import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerTargetConstantGroupRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerKindsRAM
import Mathlib.Tactic

/-!
# Last two buyer-target groups

After the wire block, floor and upper anchors again target their own
source vertex.  These two fills complete the local buyer target array.

-/

set_option autoImplicit false
set_option maxRecDepth 3072
set_option maxHeartbeats 1000000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

def writeBuyerTargetsTail : Com :=
  .seq (s.writeBuyerTargetConstantGroup .floorAnchor)
    (s.writeBuyerTargetConstantGroup .upperAnchor)

def buyerTargetsTailCost : ℕ :=
  s.buyerTargetConstantGroupCost G v .floorAnchor +
  s.buyerTargetConstantGroupCost G v .upperAnchor

theorem writeBuyerTargetsTail_run
    (B h o : ℕ)
    (hh : h = (G.inNeighbors v).card)
    (ho : o = (G.outNeighbors v).card)
    (hnB : n < B)
    (hN : (s.buyerBlockTargetWords G v).length < B)
    (σ : Env)
    (hprefix : PrefixFilled
      (s.buyerBlockTargetWords G v)
      (σ.arrs "descriptor.buyerTarget")
      (s.buyerGroupStart G v .floorAnchor))
    (hcursor : σ.vars "descriptor.i" =
      s.buyerGroupStart G v .floorAnchor)
    (hvertex : σ.vars "market.v" = v.val)
    (hdegreeIn : σ.vars "market.indeg" = h)
    (hdegreeOut : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hUniform : uniformCountBound s ≤ B) :
    ∃ τ, Run B (s.writeBuyerTargetsTail)
        σ τ (s.buyerTargetsTailCost G v) ∧
      τ.arrs "descriptor.buyerTarget" =
        s.buyerBlockTargetWords G v ∧
      τ.vars "descriptor.i" =
        (s.buyerBlockTargetWords G v).length ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, hr₁, hp₁, hi₁,
    hh₁, ho₁, hin₁, hout₁⟩ :=
    s.writeBuyerTargetConstantGroup_run
      G v .floorAnchor (by decide) B h o
      hh ho hnB hN σ
      hcursor hvertex hdegreeIn hdegreeOut
      hh2 ho2 hUniform hprefix
  have hiUpper : υ.vars "descriptor.i" =
      s.buyerGroupStart G v .upperAnchor := by
    simpa [s.buyerGroupEnd_floorAnchor G v]
      using hi₁
  have hpUpper : PrefixFilled
      (s.buyerBlockTargetWords G v)
      (υ.arrs "descriptor.buyerTarget")
      (s.buyerGroupStart G v .upperAnchor) := by
    simpa [s.buyerGroupEnd_floorAnchor G v]
      using hp₁
  have hvertexυ : υ.vars "market.v" = v.val := by
    rw [hr₁.frame_var "market.v" (by
      change "market.v" ∉ (["descriptor.value", "descriptor.size", "descriptor.end", "descriptor.i"] : List String)
      decide)]
    exact hvertex
  obtain ⟨τ, hr₂, hp₂, hi₂,
    hh₂, ho₂, hin₂, hout₂⟩ :=
    s.writeBuyerTargetConstantGroup_run
      G v .upperAnchor (by decide) B h o
      hh ho hnB hN υ
      hiUpper hvertexυ hh₁ ho₁
      hh2 ho2 hUniform hpUpper
  have hEnd := s.buyerGroupEnd_upperAnchor G v
  have hLength := s.buyerBlockTargetWords_length G v
  have hKindLength : (s.buyerBlockKindWords G v).length = (s.buyerBlockTargetWords G v).length := by
    simp only [buyerBlockKindWords, List.length_map, s.buyerBlockDescriptors_length G v, hLength]
  have hAtEnd := hp₂
  rw [hEnd, hKindLength] at hAtEnd
  have hfull : τ.arrs "descriptor.buyerTarget" =
      s.buyerBlockTargetWords G v := PrefixFilled.finish _ _ hAtEnd
  refine ⟨τ, ?_, hfull, ?_, hh₂, ho₂,
    ?_, ?_⟩
  · simpa [writeBuyerTargetsTail,
      buyerTargetsTailCost, Nat.add_assoc]
      using hr₁.seq hr₂
  · rwa [hEnd, hKindLength] at hi₂
  · exact hin₂.trans hin₁
  · exact hout₂.trans hout₁

end ThresholdMarketScale
end FairDivision.FE.Hardness
