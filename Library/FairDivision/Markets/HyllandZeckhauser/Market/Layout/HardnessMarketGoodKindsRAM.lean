import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGoodKindGroupRAM
import Mathlib.Tactic

/-!
# Five-pass local listed-good role-code writer

Starting with a preallocated local kind array, the fixed IMP+ program
writes the low, middle, high, floor-reference, and upper-reference
segments in the market's exact order.  Every pass begins at the cursor
returned by the previous pass.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

/-- The five constant group phases. -/
def writeGoodKinds : Com :=
  .seq (s.writeGoodKindGroup .low)
    (.seq (s.writeGoodKindGroup .middle)
      (.seq (s.writeGoodKindGroup .high)
        (.seq (s.writeGoodKindGroup .floorReference)
          (s.writeGoodKindGroup .upperReference))))

/-- Sum of the five charged group allowances. -/
def goodKindsCost : ℕ :=
  s.goodKindGroupCost G v .low +
  s.goodKindGroupCost G v .middle +
  s.goodKindGroupCost G v .high +
  s.goodKindGroupCost G v .floorReference +
  s.goodKindGroupCost G v .upperReference

theorem goodGroupEnd_low :
    s.goodGroupStart G v .low +
      s.goodGroupSize G v .low =
        s.goodGroupStart G v .middle := by
  simp [goodGroupStart, goodGroupSize]

theorem goodGroupEnd_middle :
    s.goodGroupStart G v .middle +
      s.goodGroupSize G v .middle =
        s.goodGroupStart G v .high := by
  simp [goodGroupStart, goodGroupSize]

theorem goodGroupEnd_high :
    s.goodGroupStart G v .high +
      s.goodGroupSize G v .high =
        s.goodGroupStart G v .floorReference := by
  simp [goodGroupStart, goodGroupSize]

theorem goodGroupEnd_floorReference :
    s.goodGroupStart G v .floorReference +
      s.goodGroupSize G v .floorReference =
        s.goodGroupStart G v .upperReference := by
  simp [goodGroupStart, goodGroupSize, Nat.add_assoc]

theorem goodGroupEnd_upperReference :
    s.goodGroupStart G v .upperReference +
      s.goodGroupSize G v .upperReference =
        (s.goodBlockKindWords G v).length := by
  simp [goodGroupStart, goodGroupSize,
    goodBlockKindWords,
    s.goodBlockDescriptors_length G v,
    listedGoodsAt, Nat.add_assoc]

theorem writeGoodKinds_run
    (B h o : ℕ)
    (ho : o = (G.outNeighbors v).card)
    (hN : (s.goodBlockKindWords G v).length < B)
    (σ : Env)
    (harr : (σ.arrs "descriptor.goodKind").length =
      (s.goodBlockKindWords G v).length)
    (hcursor : σ.vars "descriptor.i" = 0)
    (hdegreeIn : σ.vars "market.indeg" = h)
    (hdegreeOut : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hUniform : uniformCountBound s ≤ B) :
    ∃ τ, Run B (s.writeGoodKinds) σ τ
      (s.goodKindsCost G v) ∧
      τ.arrs "descriptor.goodKind" =
        s.goodBlockKindWords G v ∧
      τ.vars "descriptor.i" =
        (s.goodBlockKindWords G v).length ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hzero : PrefixFilled
      (s.goodBlockKindWords G v)
      (σ.arrs "descriptor.goodKind") 0 :=
    PrefixFilled.zero _ _ harr
  obtain ⟨σ₁, hr₁, hp₁, hi₁, hh₁,
    ho₁, hin₁, hout₁⟩ :=
    s.writeGoodKindGroup_run G v .low B h o
      ho hN σ (by simpa [goodGroupStart] using hcursor)
      hdegreeIn hdegreeOut hh2 ho2 hUniform hzero
  have hiMiddle : σ₁.vars "descriptor.i" =
      s.goodGroupStart G v .middle := by
    simpa [s.goodGroupEnd_low G v] using hi₁
  have hpMiddle : PrefixFilled
      (s.goodBlockKindWords G v)
      (σ₁.arrs "descriptor.goodKind")
      (s.goodGroupStart G v .middle) := by
    simpa [s.goodGroupEnd_low G v] using hp₁
  obtain ⟨σ₂, hr₂, hp₂, hi₂, hh₂',
    ho₂', hin₂, hout₂⟩ :=
    s.writeGoodKindGroup_run G v .middle B h o
      ho hN σ₁ hiMiddle hh₁ ho₁
      hh2 ho2 hUniform hpMiddle
  have hiHigh : σ₂.vars "descriptor.i" =
      s.goodGroupStart G v .high := by
    simpa [s.goodGroupEnd_middle G v] using hi₂
  have hpHigh : PrefixFilled
      (s.goodBlockKindWords G v)
      (σ₂.arrs "descriptor.goodKind")
      (s.goodGroupStart G v .high) := by
    simpa [s.goodGroupEnd_middle G v] using hp₂
  obtain ⟨σ₃, hr₃, hp₃, hi₃, hh₃,
    ho₃, hin₃, hout₃⟩ :=
    s.writeGoodKindGroup_run G v .high B h o
      ho hN σ₂ hiHigh hh₂' ho₂'
      hh2 ho2 hUniform hpHigh
  have hiFloor : σ₃.vars "descriptor.i" =
      s.goodGroupStart G v .floorReference := by
    simpa [s.goodGroupEnd_high G v] using hi₃
  have hpFloor : PrefixFilled
      (s.goodBlockKindWords G v)
      (σ₃.arrs "descriptor.goodKind")
      (s.goodGroupStart G v .floorReference) := by
    simpa [s.goodGroupEnd_high G v] using hp₃
  obtain ⟨σ₄, hr₄, hp₄, hi₄, hh₄,
    ho₄, hin₄, hout₄⟩ :=
    s.writeGoodKindGroup_run G v .floorReference
      B h o ho hN σ₃ hiFloor hh₃ ho₃
      hh2 ho2 hUniform hpFloor
  have hiUpper : σ₄.vars "descriptor.i" =
      s.goodGroupStart G v .upperReference := by
    simpa [s.goodGroupEnd_floorReference G v]
      using hi₄
  have hpUpper : PrefixFilled
      (s.goodBlockKindWords G v)
      (σ₄.arrs "descriptor.goodKind")
      (s.goodGroupStart G v .upperReference) := by
    simpa [s.goodGroupEnd_floorReference G v]
      using hp₄
  obtain ⟨τ, hr₅, hp₅, hi₅, hh₅,
    ho₅, hin₅, hout₅⟩ :=
    s.writeGoodKindGroup_run G v .upperReference
      B h o ho hN σ₄ hiUpper hh₄ ho₄
      hh2 ho2 hUniform hpUpper
  have hfull : τ.arrs "descriptor.goodKind" =
      s.goodBlockKindWords G v := by
    apply PrefixFilled.finish
    simpa [s.goodGroupEnd_upperReference G v]
      using hp₅
  refine ⟨τ, ?_, hfull, ?_, hh₅, ho₅,
    ?_, ?_⟩
  · simpa [writeGoodKinds, goodKindsCost,
      Nat.add_assoc] using
      (hr₁.seq (hr₂.seq
        (hr₃.seq (hr₄.seq hr₅))))
  · simpa [s.goodGroupEnd_upperReference G v]
      using hi₅
  · exact hin₅.trans
      (hin₄.trans (hin₃.trans
        (hin₂.trans hin₁)))
  · exact hout₅.trans
      (hout₄.trans (hout₃.trans
        (hout₂.trans hout₁)))

end ThresholdMarketScale
end FairDivision.FE.Hardness
