import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGoodKindsCapacityRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGoodOwnersCapacityRAM
import Mathlib.Tactic

/-!
# Two local listed-good descriptor fields at one graph vertex

The five good-kind groups and one repeated owner group share the
current listed-good population. Both passes use fixed-capacity scratch
arrays; their resulting logical prefixes are retained together for
the two global good-field copies.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketSegmentCopyStepRAM MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

def writeLocalGoodFields : Com :=
  .seq (.assign "descriptor.i" (.lit 0))
    (.seq (s.writeGoodKinds)
      (writeGoodOwners))

def localGoodFieldsCost : ℕ :=
  2 + s.goodKindsCost G v +
    (11 * s.listedGoodsAt
      (G.outNeighbors v).card + 10)

theorem writeLocalGoodFields_run
    (hG : G.IsAdmissible) (B : ℕ)
    (hB3 : 3 < B)
    (hnB : n < B)
    (hUniform : uniformCountBound s ≤ B)
    (hkindB : (s.goodBlockKindWords G v).length < B)
    (hownerB : (s.goodBlockOwnerWords G v).length < B)
    (σ : Env)
    (hkindCap : (s.goodBlockKindWords G v).length ≤
      (σ.arrs "descriptor.goodKind").length)
    (hownerCap : (s.goodBlockOwnerWords G v).length ≤
      (σ.arrs "descriptor.goodOwner").length)
    (hv : σ.vars "market.v" = v.val)
    (hin : σ.vars "market.indeg" =
      (G.inNeighbors v).card)
    (hout : σ.vars "market.outdeg" =
      (G.outNeighbors v).card)
    (hcount : σ.vars "market.gcount" =
      s.listedGoodsAt
        (G.outNeighbors v).card) :
    ∃ τ, Run B (s.writeLocalGoodFields)
      σ τ (s.localGoodFieldsCost G v) ∧
      SourcePrefix "descriptor.goodKind"
        (s.goodBlockKindWords G v) τ ∧
      SourcePrefix "descriptor.goodOwner"
        (s.goodBlockOwnerWords G v) τ ∧
      τ.vars "market.v" = v.val ∧
      τ.vars "market.indeg" =
        (G.inNeighbors v).card ∧
      τ.vars "market.outdeg" =
        (G.outNeighbors v).card ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let σ₁ := σ.setVar "descriptor.i" 0
  have hrZero : Run B
      (.assign "descriptor.i" (.lit 0))
      σ σ₁ 2 := by
    simpa [σ₁, Expr.size] using
      (Run.assign (evalB_lit (by omega)))
  obtain ⟨σ₂, hrKinds, hkind₂, _,
      hin₂, hout₂, hinTape₂, houtTape₂⟩ :=
    s.writeGoodKinds_capacity G v B
      (G.inNeighbors v).card
      (G.outNeighbors v).card
      rfl hkindB σ₁
      (by simpa [σ₁] using hkindCap)
      (by simp [σ₁, Env.setVar])
      (by simpa [σ₁, Env.setVar] using hin)
      (by simpa [σ₁, Env.setVar] using hout)
      (hG.2.1 v) ((hG.2.2 v).2)
      hUniform
  have hownerCap₂ :
      (s.goodBlockOwnerWords G v).length ≤
        (σ₂.arrs "descriptor.goodOwner").length := by
    rw [hrKinds.frame_arr "descriptor.goodOwner"
      (by
        simp [writeGoodKinds, writeGoodKindGroup, MarketConstantGroupRAM.writeConstantGroup,
          MarketGroupCountAssignRAM.assignGroupSize, MarketConstantGroupRAM.assignBlockEnd,
          MarketConstantBlockRAM.fillConstantBlock, MarketConstantBlockRAM.putConstant, Com.warrs])]
    simpa [σ₁] using hownerCap
  have hcount₂ : σ₂.vars "market.gcount" =
      s.listedGoodsAt (G.outNeighbors v).card := by
    rw [hrKinds.frame_var "market.gcount"
      (by
        simp [writeGoodKinds, writeGoodKindGroup, MarketConstantGroupRAM.writeConstantGroup,
          MarketGroupCountAssignRAM.assignGroupSize, MarketConstantGroupRAM.assignBlockEnd,
          MarketConstantBlockRAM.fillConstantBlock, MarketConstantBlockRAM.putConstant, Com.wvars])]
    simpa [σ₁, Env.setVar] using hcount
  have hv₂ : σ₂.vars "market.v" = v.val := by
    rw [hrKinds.frame_var "market.v" (by
        simp [writeGoodKinds, writeGoodKindGroup, MarketConstantGroupRAM.writeConstantGroup,
          MarketGroupCountAssignRAM.assignGroupSize, MarketConstantGroupRAM.assignBlockEnd,
          MarketConstantBlockRAM.fillConstantBlock, MarketConstantBlockRAM.putConstant, Com.wvars])]
    simpa [σ₁, Env.setVar] using hv
  obtain ⟨τ, hrOwner, hownerτ,
      _, hinTapeτ, houtTapeτ⟩ :=
    s.writeGoodOwners_capacity G v B hnB
      hownerB σ₂ hownerCap₂ hcount₂ hv₂
  have hkindτ : SourcePrefix
      "descriptor.goodKind"
      (s.goodBlockKindWords G v) τ := by
    intro j hj
    rw [hrOwner.frame_arr "descriptor.goodKind"
      (by decide)]
    exact hkind₂ j hj
  have hvτ : τ.vars "market.v" = v.val := by
    rw [hrOwner.frame_var "market.v" (by decide)]
    exact hv₂
  have hinτ : τ.vars "market.indeg" =
      (G.inNeighbors v).card := by
    rw [hrOwner.frame_var "market.indeg"
      (by decide)]
    exact hin₂
  have houtτ : τ.vars "market.outdeg" =
      (G.outNeighbors v).card := by
    rw [hrOwner.frame_var "market.outdeg"
      (by decide)]
    exact hout₂
  refine ⟨τ, ?_, hkindτ, hownerτ,
    hvτ, hinτ, houtτ, ?_, ?_⟩
  · have h := hrZero.seq (hrKinds.seq hrOwner)
    simpa [writeLocalGoodFields,
      localGoodFieldsCost,
      Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using h
  · exact hinTapeτ.trans
      (hinTape₂.trans
        (hrZero.frame_inp (by decide)))
  · exact houtTapeτ.trans
      (houtTape₂.trans
        (hrZero.out_eq (by decide)))

end ThresholdMarketScale
end FairDivision.FE.Hardness
