import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerKindGroupRAM
import Mathlib.Tactic

/-!
# Six-pass local buyer role-code writer

The lower-link, upper, floor, wire, floor-anchor, and upper-anchor
groups are filled in their exact local market order.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

def writeBuyerKinds : Com :=
  .seq (s.writeBuyerKindGroup .lower)
    (.seq (s.writeBuyerKindGroup .upper)
      (.seq (s.writeBuyerKindGroup .floor)
        (.seq (s.writeBuyerKindGroup .wire)
          (.seq (s.writeBuyerKindGroup .floorAnchor)
            (s.writeBuyerKindGroup .upperAnchor)))))

def buyerKindsCost : ℕ :=
  s.buyerKindGroupCost G v .lower +
  s.buyerKindGroupCost G v .upper +
  s.buyerKindGroupCost G v .floor +
  s.buyerKindGroupCost G v .wire +
  s.buyerKindGroupCost G v .floorAnchor +
  s.buyerKindGroupCost G v .upperAnchor

theorem buyerGroupEnd_lower :
    s.buyerGroupStart G v .lower +
      s.buyerGroupSize G v .lower =
        s.buyerGroupStart G v .upper := by
  simp [buyerGroupStart, buyerGroupSize]

theorem buyerGroupEnd_upper :
    s.buyerGroupStart G v .upper +
      s.buyerGroupSize G v .upper =
        s.buyerGroupStart G v .floor := by
  simp [buyerGroupStart, buyerGroupSize]

theorem buyerGroupEnd_floor :
    s.buyerGroupStart G v .floor +
      s.buyerGroupSize G v .floor =
        s.buyerGroupStart G v .wire := by
  simp [buyerGroupStart, buyerGroupSize]

theorem buyerGroupEnd_wire :
    s.buyerGroupStart G v .wire +
      s.buyerGroupSize G v .wire =
        s.buyerGroupStart G v .floorAnchor := by
  simp [buyerGroupStart, buyerGroupSize, Nat.add_assoc]

theorem buyerGroupEnd_floorAnchor :
    s.buyerGroupStart G v .floorAnchor +
      s.buyerGroupSize G v .floorAnchor =
        s.buyerGroupStart G v .upperAnchor := by
  simp [buyerGroupStart, buyerGroupSize, Nat.add_assoc]

theorem buyerGroupEnd_upperAnchor :
    s.buyerGroupStart G v .upperAnchor +
      s.buyerGroupSize G v .upperAnchor =
        (s.buyerBlockKindWords G v).length := by
  simp [buyerGroupStart, buyerGroupSize,
    buyerBlockKindWords,
    s.buyerBlockDescriptors_length G v,
    listedBuyersAt, Nat.add_assoc]

theorem writeBuyerKinds_run
    (B h o : ℕ)
    (hh : h = (G.inNeighbors v).card)
    (ho : o = (G.outNeighbors v).card)
    (hN : (s.buyerBlockKindWords G v).length < B)
    (σ : Env)
    (harr : (σ.arrs "descriptor.buyerKind").length =
      (s.buyerBlockKindWords G v).length)
    (hcursor : σ.vars "descriptor.i" = 0)
    (hdegreeIn : σ.vars "market.indeg" = h)
    (hdegreeOut : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hUniform : uniformCountBound s ≤ B) :
    ∃ τ, Run B (s.writeBuyerKinds) σ τ
      (s.buyerKindsCost G v) ∧
      τ.arrs "descriptor.buyerKind" =
        s.buyerBlockKindWords G v ∧
      τ.vars "descriptor.i" =
        (s.buyerBlockKindWords G v).length ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hzero : PrefixFilled
      (s.buyerBlockKindWords G v)
      (σ.arrs "descriptor.buyerKind") 0 :=
    PrefixFilled.zero _ _ harr
  obtain ⟨σ₁, hr₁, hp₁, hi₁, hh₁,
    ho₁, hin₁, hout₁⟩ :=
    s.writeBuyerKindGroup_run G v .lower B h o
      hh ho hN σ
      (by simpa [buyerGroupStart] using hcursor)
      hdegreeIn hdegreeOut hh2 ho2
      hUniform hzero
  have hiUpper : σ₁.vars "descriptor.i" =
      s.buyerGroupStart G v .upper := by
    simpa [s.buyerGroupEnd_lower G v] using hi₁
  have hpUpper : PrefixFilled
      (s.buyerBlockKindWords G v)
      (σ₁.arrs "descriptor.buyerKind")
      (s.buyerGroupStart G v .upper) := by
    simpa [s.buyerGroupEnd_lower G v] using hp₁
  obtain ⟨σ₂, hr₂, hp₂, hi₂, hh₂',
    ho₂', hin₂, hout₂⟩ :=
    s.writeBuyerKindGroup_run G v .upper B h o
      hh ho hN σ₁ hiUpper hh₁ ho₁ hh2 ho2
      hUniform hpUpper
  have hiFloor : σ₂.vars "descriptor.i" =
      s.buyerGroupStart G v .floor := by
    simpa [s.buyerGroupEnd_upper G v] using hi₂
  have hpFloor : PrefixFilled
      (s.buyerBlockKindWords G v)
      (σ₂.arrs "descriptor.buyerKind")
      (s.buyerGroupStart G v .floor) := by
    simpa [s.buyerGroupEnd_upper G v] using hp₂
  obtain ⟨σ₃, hr₃, hp₃, hi₃, hh₃,
    ho₃, hin₃, hout₃⟩ :=
    s.writeBuyerKindGroup_run G v .floor B h o
      hh ho hN σ₂ hiFloor hh₂' ho₂' hh2 ho2
      hUniform hpFloor
  have hiWire : σ₃.vars "descriptor.i" =
      s.buyerGroupStart G v .wire := by
    simpa [s.buyerGroupEnd_floor G v] using hi₃
  have hpWire : PrefixFilled
      (s.buyerBlockKindWords G v)
      (σ₃.arrs "descriptor.buyerKind")
      (s.buyerGroupStart G v .wire) := by
    simpa [s.buyerGroupEnd_floor G v] using hp₃
  obtain ⟨σ₄, hr₄, hp₄, hi₄, hh₄,
    ho₄, hin₄, hout₄⟩ :=
    s.writeBuyerKindGroup_run G v .wire B h o
      hh ho hN σ₃ hiWire hh₃ ho₃ hh2 ho2
      hUniform hpWire
  have hiFloorAnchor : σ₄.vars "descriptor.i" =
      s.buyerGroupStart G v .floorAnchor := by
    simpa [s.buyerGroupEnd_wire G v] using hi₄
  have hpFloorAnchor : PrefixFilled
      (s.buyerBlockKindWords G v)
      (σ₄.arrs "descriptor.buyerKind")
      (s.buyerGroupStart G v .floorAnchor) := by
    simpa [s.buyerGroupEnd_wire G v] using hp₄
  obtain ⟨σ₅, hr₅, hp₅, hi₅, hh₅,
    ho₅, hin₅, hout₅⟩ :=
    s.writeBuyerKindGroup_run G v .floorAnchor
      B h o hh ho hN σ₄ hiFloorAnchor
      hh₄ ho₄ hh2 ho2 hUniform hpFloorAnchor
  have hiUpperAnchor : σ₅.vars "descriptor.i" =
      s.buyerGroupStart G v .upperAnchor := by
    simpa [s.buyerGroupEnd_floorAnchor G v]
      using hi₅
  have hpUpperAnchor : PrefixFilled
      (s.buyerBlockKindWords G v)
      (σ₅.arrs "descriptor.buyerKind")
      (s.buyerGroupStart G v .upperAnchor) := by
    simpa [s.buyerGroupEnd_floorAnchor G v]
      using hp₅
  obtain ⟨τ, hr₆, hp₆, hi₆, hh₆,
    ho₆, hin₆, hout₆⟩ :=
    s.writeBuyerKindGroup_run G v .upperAnchor
      B h o hh ho hN σ₅ hiUpperAnchor
      hh₅ ho₅ hh2 ho2 hUniform hpUpperAnchor
  have hfull : τ.arrs "descriptor.buyerKind" =
      s.buyerBlockKindWords G v := by
    apply PrefixFilled.finish
    simpa [s.buyerGroupEnd_upperAnchor G v]
      using hp₆
  refine ⟨τ, ?_, hfull, ?_, hh₆, ho₆,
    ?_, ?_⟩
  · simpa [writeBuyerKinds, buyerKindsCost,
      Nat.add_assoc] using
      (hr₁.seq (hr₂.seq (hr₃.seq
        (hr₄.seq (hr₅.seq hr₆)))))
  · simpa [s.buyerGroupEnd_upperAnchor G v]
      using hi₆
  · exact hin₆.trans
      (hin₅.trans (hin₄.trans
        (hin₃.trans (hin₂.trans hin₁))))
  · exact hout₆.trans
      (hout₅.trans (hout₄.trans
        (hout₃.trans (hout₂.trans hout₁))))

end ThresholdMarketScale
end FairDivision.FE.Hardness
