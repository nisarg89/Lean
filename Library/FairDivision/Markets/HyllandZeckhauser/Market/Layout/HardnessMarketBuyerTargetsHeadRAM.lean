import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerTargetConstantGroupRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerKindsRAM
import Mathlib.Tactic

/-!
# First three buyer-target groups

Lower-link, upper, and floor buyers all target their owning graph
vertex.  These three constant fills prepare the prefix immediately
before the variable wire target block.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

def writeBuyerTargetsHead : Com :=
  .seq (s.writeBuyerTargetConstantGroup .lower)
    (.seq (s.writeBuyerTargetConstantGroup .upper)
      (s.writeBuyerTargetConstantGroup .floor))

def buyerTargetsHeadCost : ℕ :=
  s.buyerTargetConstantGroupCost G v .lower +
  s.buyerTargetConstantGroupCost G v .upper +
  s.buyerTargetConstantGroupCost G v .floor

theorem writeBuyerTargetsHead_run
    (B h o : ℕ)
    (hh : h = (G.inNeighbors v).card)
    (ho : o = (G.outNeighbors v).card)
    (hnB : n < B)
    (hN : (s.buyerBlockTargetWords G v).length < B)
    (σ : Env)
    (harr : (σ.arrs "descriptor.buyerTarget").length =
      (s.buyerBlockTargetWords G v).length)
    (hcursor : σ.vars "descriptor.i" = 0)
    (hvertex : σ.vars "market.v" = v.val)
    (hdegreeIn : σ.vars "market.indeg" = h)
    (hdegreeOut : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hUniform : uniformCountBound s ≤ B) :
    ∃ τ, Run B (s.writeBuyerTargetsHead)
        σ τ (s.buyerTargetsHeadCost G v) ∧
      PrefixFilled (s.buyerBlockTargetWords G v)
        (τ.arrs "descriptor.buyerTarget")
        (s.buyerGroupStart G v .wire) ∧
      τ.vars "descriptor.i" =
        s.buyerGroupStart G v .wire ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hzero : PrefixFilled
      (s.buyerBlockTargetWords G v)
      (σ.arrs "descriptor.buyerTarget") 0 :=
    PrefixFilled.zero _ _ harr
  obtain ⟨σ₁, hr₁, hp₁, hi₁,
    hh₁, ho₁, hin₁, hout₁⟩ :=
    s.writeBuyerTargetConstantGroup_run
      G v .lower (by decide) B h o
      hh ho hnB hN σ
      (by simpa [buyerGroupStart] using hcursor)
      hvertex hdegreeIn hdegreeOut
      hh2 ho2 hUniform hzero
  have hiUpper : σ₁.vars "descriptor.i" =
      s.buyerGroupStart G v .upper := by
    simpa [s.buyerGroupEnd_lower G v] using hi₁
  have hpUpper : PrefixFilled
      (s.buyerBlockTargetWords G v)
      (σ₁.arrs "descriptor.buyerTarget")
      (s.buyerGroupStart G v .upper) := by
    simpa [s.buyerGroupEnd_lower G v] using hp₁
  have hvertex₁ : σ₁.vars "market.v" = v.val := by
    rw [hr₁.frame_var "market.v" (by
      change "market.v" ∉ (["descriptor.value", "descriptor.size", "descriptor.end", "descriptor.i"] : List String)
      decide)]
    exact hvertex
  obtain ⟨σ₂, hr₂, hp₂, hi₂,
    hh₂, ho₂, hin₂, hout₂⟩ :=
    s.writeBuyerTargetConstantGroup_run
      G v .upper (by decide) B h o
      hh ho hnB hN σ₁
      hiUpper hvertex₁ hh₁ ho₁
      hh2 ho2 hUniform hpUpper
  have hiFloor : σ₂.vars "descriptor.i" =
      s.buyerGroupStart G v .floor := by
    simpa [s.buyerGroupEnd_upper G v] using hi₂
  have hpFloor : PrefixFilled
      (s.buyerBlockTargetWords G v)
      (σ₂.arrs "descriptor.buyerTarget")
      (s.buyerGroupStart G v .floor) := by
    simpa [s.buyerGroupEnd_upper G v] using hp₂
  have hvertex₂ : σ₂.vars "market.v" = v.val := by
    rw [hr₂.frame_var "market.v" (by
      change "market.v" ∉ (["descriptor.value", "descriptor.size", "descriptor.end", "descriptor.i"] : List String)
      decide)]
    exact hvertex₁
  obtain ⟨τ, hr₃, hp₃, hi₃,
    hh₃, ho₃, hin₃, hout₃⟩ :=
    s.writeBuyerTargetConstantGroup_run
      G v .floor (by decide) B h o
      hh ho hnB hN σ₂
      hiFloor hvertex₂ hh₂ ho₂
      hh2 ho2 hUniform hpFloor
  refine ⟨τ, ?_, ?_, ?_, hh₃, ho₃,
    ?_, ?_⟩
  · simpa [writeBuyerTargetsHead,
      buyerTargetsHeadCost, Nat.add_assoc]
      using hr₁.seq (hr₂.seq hr₃)
  · simpa [s.buyerGroupEnd_floor G v] using hp₃
  · simpa [s.buyerGroupEnd_floor G v] using hi₃
  · exact hin₃.trans (hin₂.trans hin₁)
  · exact hout₃.trans (hout₂.trans hout₁)

end ThresholdMarketScale
end FairDivision.FE.Hardness
