import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGoodGroupSegments
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketConstantGroupRAM
import Mathlib.Tactic

/-!
# One costed listed-good role-code group

The five listed-good groups share one command shape: set the fixed role
code, evaluate that group's population expression, and fill the next
constant interval of a local descriptor-kind array.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketGroupCountExpr MarketConstantGroupRAM
open MarketTagArrayPrefix MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

/-- The local target array of numeric good role codes. -/
def goodBlockKindWords : List ℕ :=
  (s.goodBlockDescriptors G v).map (·.kind)

/-- A fixed group value, followed by its counted block writer. -/
def writeGoodKindGroup (g : GoodGroup) : Com :=
  .seq
    (.assign "descriptor.value" (.lit (goodGroupCode g)))
    (writeConstantGroup s g.countGroup "descriptor.goodKind")

/-- Charged instruction allowance for one listed-good role group. -/
def goodKindGroupCost (g : GoodGroup) : ℕ :=
  2 + (1 + (g.countGroup.expr s).size) + 4 +
    (11 * s.goodGroupSize G v g + 4)

theorem writeGoodKindGroup_run
    (g : GoodGroup) (B h o : ℕ)
    (ho : o = (G.outNeighbors v).card)
    (hN : (s.goodBlockKindWords G v).length < B)
    (σ : Env)
    (hcursor : σ.vars "descriptor.i" =
      s.goodGroupStart G v g)
    (hdegreeIn : σ.vars "market.indeg" = h)
    (hdegreeOut : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hUniform : uniformCountBound s ≤ B)
    (hprefix : PrefixFilled
      (s.goodBlockKindWords G v)
      (σ.arrs "descriptor.goodKind")
      (s.goodGroupStart G v g)) :
    ∃ τ,
      Run B (s.writeGoodKindGroup g)
        σ τ (s.goodKindGroupCost G v g) ∧
      PrefixFilled
        (s.goodBlockKindWords G v)
        (τ.arrs "descriptor.goodKind")
        (s.goodGroupStart G v g +
          s.goodGroupSize G v g) ∧
      τ.vars "descriptor.i" =
        s.goodGroupStart G v g +
          s.goodGroupSize G v g ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let code := goodGroupCode g
  have hlen : (s.goodBlockKindWords G v).length =
      s.listedGoodsAt (G.outNeighbors v).card := by
    simpa [goodBlockKindWords] using
      s.goodBlockDescriptors_length G v
  have hlow : 64 ≤ s.lowGoods
      (G.outNeighbors v).card := by
    unfold ThresholdMarketScale.lowGoods
    omega
  have htotal : s.lowGoods
      (G.outNeighbors v).card ≤
        s.listedGoodsAt (G.outNeighbors v).card := by
    unfold ThresholdMarketScale.listedGoodsAt
    omega
  have hword : 6 < B := by omega
  have hcodeB : code < B := by
    cases g <;> simp [code, goodGroupCode] <;> omega
  have hsize : g.countGroup.count s h o =
      s.goodGroupSize G v g := by
    rw [ho]
    exact (s.goodGroupSize_eq_count G v g h).symm
  let υ := σ.setVar "descriptor.value" code
  have hrCode : Run B
      (.assign "descriptor.value" (.lit code))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign
        (evalB_lit (B := B) (σ := σ) hcodeB))
  have hcursorυ : υ.vars "descriptor.i" =
      s.goodGroupStart G v g := by
    simpa [υ, Env.setVar] using hcursor
  have hdegreeInυ : υ.vars "market.indeg" = h := by
    simpa [υ, Env.setVar] using hdegreeIn
  have hdegreeOutυ : υ.vars "market.outdeg" = o := by
    simpa [υ, Env.setVar] using hdegreeOut
  have hprefixυ : PrefixFilled
      (s.goodBlockKindWords G v)
      (υ.arrs "descriptor.goodKind")
      (s.goodGroupStart G v g) := by
    simpa [υ] using hprefix
  have hlimit :
      s.goodGroupStart G v g +
        g.countGroup.count s h o ≤
          (s.goodBlockKindWords G v).length := by
    rw [hsize]
    simpa [hlen] using s.goodGroupEnd_le G v g
  have hblock : ∀ (i : ℕ)
      (hi : s.goodGroupStart G v g ≤ i)
      (hj : i < s.goodGroupStart G v g +
        g.countGroup.count s h o),
      (s.goodBlockKindWords G v)[i]'(by omega) =
        code := by
    intro i hi hj
    have hj' : i < s.goodGroupStart G v g +
        s.goodGroupSize G v g := by
      simpa [hsize] using hj
    simpa [goodBlockKindWords, code] using
      (s.goodBlockKind_at_group G v g i hi hj')
  obtain ⟨τ, hrGroup, hprefixτ,
    hcursorτ, hinτ, houtτ, hinpτ, houtpτ⟩ :=
    writeConstantGroup_run
      s g.countGroup "descriptor.goodKind"
      (s.goodBlockKindWords G v)
      (s.goodGroupStart G v g) code B h o
      hN hlimit hcodeB hblock υ
      hcursorυ (by simp [υ, Env.setVar])
      hdegreeInυ hdegreeOutυ hh2 ho2
      hUniform hprefixυ
  refine ⟨τ, ?_, ?_, ?_, hinτ, houtτ, ?_, ?_⟩
  · simpa [writeGoodKindGroup, goodKindGroupCost,
      hsize, Nat.add_assoc] using hrCode.seq hrGroup
  · simpa [hsize] using hprefixτ
  · simpa [hsize] using hcursorτ
  · exact hinpτ.trans (hrCode.frame_inp (by change ¬False; exact not_false))
  · exact houtpτ.trans (hrCode.out_eq (by change True; trivial))

end ThresholdMarketScale
end FairDivision.FE.Hardness
