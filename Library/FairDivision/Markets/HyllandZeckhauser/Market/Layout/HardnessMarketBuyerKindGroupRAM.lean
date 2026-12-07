import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerGroupSegments
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketConstantGroupRAM
import Mathlib.Tactic

/-!
# One costed buyer role-code group

Each local buyer group receives its fixed role code, then the common
count-expression and constant-block programs fill its interval.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketGroupCountExpr MarketConstantGroupRAM
open MarketTagArrayPrefix MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

def buyerBlockKindWords : List ℕ :=
  (s.buyerBlockDescriptors G v).map (·.kind)

def writeBuyerKindGroup (g : BuyerGroup) : Com :=
  .seq
    (.assign "descriptor.value" (.lit (buyerGroupCode g)))
    (writeConstantGroup s g.countGroup "descriptor.buyerKind")

def buyerKindGroupCost (g : BuyerGroup) : ℕ :=
  2 + (1 + (g.countGroup.expr s).size) + 4 +
    (11 * s.buyerGroupSize G v g + 4)

theorem writeBuyerKindGroup_run
    (g : BuyerGroup) (B h o : ℕ)
    (hh : h = (G.inNeighbors v).card)
    (ho : o = (G.outNeighbors v).card)
    (hN : (s.buyerBlockKindWords G v).length < B)
    (σ : Env)
    (hcursor : σ.vars "descriptor.i" =
      s.buyerGroupStart G v g)
    (hdegreeIn : σ.vars "market.indeg" = h)
    (hdegreeOut : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hUniform : uniformCountBound s ≤ B)
    (hprefix : PrefixFilled
      (s.buyerBlockKindWords G v)
      (σ.arrs "descriptor.buyerKind")
      (s.buyerGroupStart G v g)) :
    ∃ τ,
      Run B (s.writeBuyerKindGroup g)
        σ τ (s.buyerKindGroupCost G v g) ∧
      PrefixFilled
        (s.buyerBlockKindWords G v)
        (τ.arrs "descriptor.buyerKind")
        (s.buyerGroupStart G v g +
          s.buyerGroupSize G v g) ∧
      τ.vars "descriptor.i" =
        s.buyerGroupStart G v g +
          s.buyerGroupSize G v g ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let code := buyerGroupCode g
  have hlen : (s.buyerBlockKindWords G v).length =
      s.listedBuyersAt (G.inNeighbors v).card
        (G.outNeighbors v).card := by
    simpa [buyerBlockKindWords] using
      s.buyerBlockDescriptors_length G v
  have hlower : 251 ≤ s.lowerLinks
      (G.inNeighbors v).card := by
    rw [← hh]
    unfold ThresholdMarketScale.lowerLinks
    omega
  have hlowerTotal : s.lowerLinks
      (G.inNeighbors v).card ≤
      s.listedBuyersAt (G.inNeighbors v).card
        (G.outNeighbors v).card := by
    unfold ThresholdMarketScale.listedBuyersAt
    omega
  have hword : 6 < B := by omega
  have hcodeB : code < B := by
    cases g <;> simp [code, buyerGroupCode] <;> omega
  have hsize : g.countGroup.count s h o =
      s.buyerGroupSize G v g := by
    exact (s.buyerGroupSize_eq_count
      G v g h o hh ho).symm
  let υ := σ.setVar "descriptor.value" code
  have hrCode : Run B
      (.assign "descriptor.value" (.lit code))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign
        (evalB_lit (B := B) (σ := σ) hcodeB))
  have hcursorυ : υ.vars "descriptor.i" =
      s.buyerGroupStart G v g := by
    simpa [υ, Env.setVar] using hcursor
  have hdegreeInυ : υ.vars "market.indeg" = h := by
    simpa [υ, Env.setVar] using hdegreeIn
  have hdegreeOutυ : υ.vars "market.outdeg" = o := by
    simpa [υ, Env.setVar] using hdegreeOut
  have hprefixυ : PrefixFilled
      (s.buyerBlockKindWords G v)
      (υ.arrs "descriptor.buyerKind")
      (s.buyerGroupStart G v g) := by
    simpa [υ] using hprefix
  have hlimit :
      s.buyerGroupStart G v g +
        g.countGroup.count s h o ≤
          (s.buyerBlockKindWords G v).length := by
    rw [hsize]
    simpa [hlen] using s.buyerGroupEnd_le G v g
  have hblock : ∀ (i : ℕ)
      (hi : s.buyerGroupStart G v g ≤ i)
      (hj : i < s.buyerGroupStart G v g +
        g.countGroup.count s h o),
      (s.buyerBlockKindWords G v)[i]'(by omega) =
        code := by
    intro i hi hj
    have hj' : i < s.buyerGroupStart G v g +
        s.buyerGroupSize G v g := by
      simpa [hsize] using hj
    simpa [buyerBlockKindWords, code] using
      (s.buyerBlockKind_at_group G v g i hi hj')
  obtain ⟨τ, hrGroup, hprefixτ,
    hcursorτ, hinτ, houtτ, hinpτ, houtpτ⟩ :=
    writeConstantGroup_run
      s g.countGroup "descriptor.buyerKind"
      (s.buyerBlockKindWords G v)
      (s.buyerGroupStart G v g) code B h o
      hN hlimit hcodeB hblock υ
      hcursorυ (by simp [υ, Env.setVar])
      hdegreeInυ hdegreeOutυ hh2 ho2
      hUniform hprefixυ
  refine ⟨τ, ?_, ?_, ?_, hinτ, houtτ, ?_, ?_⟩
  · simpa [writeBuyerKindGroup, buyerKindGroupCost,
      hsize, Nat.add_assoc] using hrCode.seq hrGroup
  · simpa [hsize] using hprefixτ
  · simpa [hsize] using hcursorτ
  · exact hinpτ.trans (hrCode.frame_inp (by change ¬False; exact not_false))
  · exact houtpτ.trans (hrCode.out_eq (by change True; trivial))

end ThresholdMarketScale
end FairDivision.FE.Hardness
