import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerTargetSegments
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketConstantGroupRAM
import Mathlib.Tactic

/-!
# Constant target words outside the wire buyer block

For each of the other five buyer roles the target is the current graph
vertex.  This command writes one such interval after evaluating its
population.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketGroupCountExpr MarketConstantGroupRAM
open MarketTagArrayPrefix MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

def writeBuyerTargetConstantGroup
    (g : BuyerGroup) : Com :=
  .seq (.assign "descriptor.value" (.var "market.v"))
    (writeConstantGroup s g.countGroup
      "descriptor.buyerTarget")

def buyerTargetConstantGroupCost
    (g : BuyerGroup) : ℕ :=
  2 + (1 + (g.countGroup.expr s).size) + 4 +
    (11 * s.buyerGroupSize G v g + 4)

theorem writeBuyerTargetConstantGroup_run
    (g : BuyerGroup) (hg : g ≠ .wire)
    (B h o : ℕ)
    (hh : h = (G.inNeighbors v).card)
    (ho : o = (G.outNeighbors v).card)
    (hnB : n < B)
    (hN : (s.buyerBlockTargetWords G v).length < B)
    (σ : Env)
    (hcursor : σ.vars "descriptor.i" =
      s.buyerGroupStart G v g)
    (hvertex : σ.vars "market.v" = v.val)
    (hdegreeIn : σ.vars "market.indeg" = h)
    (hdegreeOut : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hUniform : uniformCountBound s ≤ B)
    (hprefix : PrefixFilled
      (s.buyerBlockTargetWords G v)
      (σ.arrs "descriptor.buyerTarget")
      (s.buyerGroupStart G v g)) :
    ∃ τ,
      Run B (s.writeBuyerTargetConstantGroup g)
        σ τ (s.buyerTargetConstantGroupCost G v g) ∧
      PrefixFilled
        (s.buyerBlockTargetWords G v)
        (τ.arrs "descriptor.buyerTarget")
        (s.buyerGroupStart G v g +
          s.buyerGroupSize G v g) ∧
      τ.vars "descriptor.i" =
        s.buyerGroupStart G v g +
          s.buyerGroupSize G v g ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hvB : v.val < B := v.isLt.trans hnB
  have hsize : g.countGroup.count s h o =
      s.buyerGroupSize G v g :=
    (s.buyerGroupSize_eq_count G v g h o hh ho).symm
  let υ := σ.setVar "descriptor.value" v.val
  have hval : (Expr.var "market.v").evalB B σ =
      some v.val := by
    simpa only [hvertex] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.v")
        (by simpa only [hvertex] using hvB))
  have hrValue : Run B
      (.assign "descriptor.value" (.var "market.v"))
      σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign hval
  have hcursorυ : υ.vars "descriptor.i" =
      s.buyerGroupStart G v g := by
    simpa [υ, Env.setVar] using hcursor
  have hdegreeInυ : υ.vars "market.indeg" = h := by
    simpa [υ, Env.setVar] using hdegreeIn
  have hdegreeOutυ : υ.vars "market.outdeg" = o := by
    simpa [υ, Env.setVar] using hdegreeOut
  have hprefixυ : PrefixFilled
      (s.buyerBlockTargetWords G v)
      (υ.arrs "descriptor.buyerTarget")
      (s.buyerGroupStart G v g) := by
    simpa [υ] using hprefix
  have hlimit :
      s.buyerGroupStart G v g +
        g.countGroup.count s h o ≤
          (s.buyerBlockTargetWords G v).length := by
    rw [hsize]
    simpa [s.buyerBlockTargetWords_length G v] using
      s.buyerGroupEnd_le G v g
  have hblock : ∀ (i : ℕ)
      (hi : s.buyerGroupStart G v g ≤ i)
      (hj : i < s.buyerGroupStart G v g +
        g.countGroup.count s h o),
      (s.buyerBlockTargetWords G v)[i]'(by omega) =
        v.val := by
    intro i hi hj
    have hj' : i < s.buyerGroupStart G v g +
        s.buyerGroupSize G v g := by
      simpa [hsize] using hj
    exact s.buyerBlockTarget_at_nonwire
      G v g hg i hi hj'
  obtain ⟨τ, hrGroup, hprefixτ,
    hcursorτ, hinτ, houtτ, hinpτ, houtpτ⟩ :=
    writeConstantGroup_run
      s g.countGroup "descriptor.buyerTarget"
      (s.buyerBlockTargetWords G v)
      (s.buyerGroupStart G v g) v.val B h o
      hN hlimit hvB hblock υ
      hcursorυ (by simp [υ, Env.setVar])
      hdegreeInυ hdegreeOutυ hh2 ho2
      hUniform hprefixυ
  refine ⟨τ, ?_, ?_, ?_, hinτ, houtτ, ?_, ?_⟩
  · simpa [writeBuyerTargetConstantGroup,
      buyerTargetConstantGroupCost,
      hsize, Nat.add_assoc] using
      hrValue.seq hrGroup
  · simpa [hsize] using hprefixτ
  · simpa [hsize] using hcursorτ
  · exact hinpτ.trans (hrValue.frame_inp (by decide))
  · exact houtpτ.trans (hrValue.out_eq (by decide))

end ThresholdMarketScale
end FairDivision.FE.Hardness
