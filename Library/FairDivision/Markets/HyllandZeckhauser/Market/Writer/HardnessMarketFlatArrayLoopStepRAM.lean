import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatArrayRepresentation
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix

/-!
# One row-major step of the FE market-tag array builder

At cursor `i`, the five source arrays describe precisely the `i`th
buyer-good pair. The costed cell command writes its semantic tag, and the
cursor advances. The completed-prefix invariant is preserved.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketFlatCellRAM
open MarketNumericDecision

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def MarketBuildInvariant (σ : Env) : Prop :=
  s.FlatDescriptorArrays G hG σ ∧
  PrefixFilled (s.marketTagTable G hG)
    (σ.arrs "market.tags") (σ.vars "market.cell") ∧
  σ.vars "market.count" =
    s.marketSize G * s.marketSize G

/-- The complete loop body stores one exact tag and advances the flat
cursor. -/
def buildMarketStep : Com :=
  .seq (buildCell "market.tags")
    (.assign "market.cell"
      (.add (.var "market.cell") (.lit 1)))

theorem buildMarketStep_spec
    (B : ℕ) (hB : 6 < B) (hnB : n < B)
    (hNB : s.marketSize G * s.marketSize G < B) :
    Spec B
      (fun σ => s.MarketBuildInvariant G hG σ ∧
        σ.vars "market.cell" <
          s.marketSize G * s.marketSize G)
      buildMarketStep
      (fun σ τ => s.MarketBuildInvariant G hG τ ∧
        τ.vars "market.cell" = σ.vars "market.cell" + 1)
      (4 * MarketNumericDecision.marketDecision.height + 24) := by
  intro σ ⟨⟨hflat, hprefix, hcount⟩, hlt⟩
  let i := σ.vars "market.cell"
  let pairs := s.flatDescriptorPairs G hG
  let p := pairs[i]'(by
    simpa only [pairs, s.flatDescriptorPairs_length G hG] using hlt)
  have hiTarget : i < (s.marketTagTable G hG).length := by
    simpa only [s.marketTagTable_length G hG] using hlt
  have hiPairs : i < pairs.length := by
    simpa only [pairs, s.flatDescriptorPairs_length G hG] using hlt
  have hcell : MarketFlatDescriptorReaderRAM.DescriptorArrayCell
      p.1 p.2 i σ := by
    simpa only [pairs, p] using
      (s.flatDescriptorArrayCell G hG σ hflat i hiPairs)
  have hkind : p.1.kind ≤ 5 ∧ p.2.kind ≤ 5 :=
    s.flatDescriptorPairs_kind_le G hG p
      (List.getElem_mem hiPairs)
  have hiB : i < B := hlt.trans hNB
  have hiArr : i < (σ.arrs "market.tags").length := by
    simpa [hprefix.1] using hiTarget
  obtain ⟨υ, hrCell, htags, hiυ, houtυ⟩ :=
    MarketFlatCellRAM.buildCell_run B hB hnB
      "market.tags" i p.1 p.2 hkind.1 hkind.2
      σ rfl hiB hcell hiArr
  have hflatυ : s.FlatDescriptorArrays G hG υ := by
    rcases hflat with ⟨hbk, hbo, hbt, hgk, hgo⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hrCell.frame_arr "cells.buyer.kind" (by decide)]
      exact hbk
    · rw [hrCell.frame_arr "cells.buyer.owner" (by decide)]
      exact hbo
    · rw [hrCell.frame_arr "cells.buyer.target" (by decide)]
      exact hbt
    · rw [hrCell.frame_arr "cells.good.kind" (by decide)]
      exact hgk
    · rw [hrCell.frame_arr "cells.good.owner" (by decide)]
      exact hgo
  have htag : numericMarketTag p.1 p.2 =
      (s.marketTagTable G hG)[i] := by
    have hwords := s.flatDescriptorPairs_tags_eq_marketTagTable G hG
    have hget :=
      congrArg (fun l : List ℕ => l[i]?) hwords
    simpa [pairs, p, List.getElem?_eq_getElem hiPairs,
      List.getElem?_eq_getElem hiTarget] using hget
  have hprefixυ : PrefixFilled
      (s.marketTagTable G hG)
      (υ.arrs "market.tags") (i + 1) := by
    rw [htags, htag]
    exact PrefixFilled.step
      (s.marketTagTable G hG)
      (σ.arrs "market.tags") i hprefix hiTarget
  have hcountυ : υ.vars "market.count" =
      s.marketSize G * s.marketSize G := by
    rw [hrCell.frame_var "market.count" (by decide)]
    exact hcount
  have hiυB : υ.vars "market.cell" < B := by
    simpa only [hiυ] using hiB
  have hidx : (Expr.var "market.cell").evalB B υ =
      some i := by
    simpa only [hiυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.cell") hiυB)
  have hone : (Expr.lit 1).evalB B υ = some 1 :=
    evalB_lit (by omega)
  have hiNextB : i + 1 < B := by omega
  have hnext : (Expr.add (.var "market.cell") (.lit 1)).evalB B υ =
      some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hidx hone
        (show Bop.add.apply i 1 < B by
          simpa only [Bop.apply_add] using hiNextB))
  let τ := υ.setVar "market.cell" (i + 1)
  have hrInc : Run B
      (.assign "market.cell"
        (.add (.var "market.cell") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hnext)
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [buildMarketStep, Nat.add_assoc] using
      (hrCell.seq hrInc)
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [τ, FlatDescriptorArrays, Env.setVar] using hflatυ
    · simpa [τ] using hprefixυ
    · simpa [τ, Env.setVar] using hcountυ
  · simp [τ, i, Env.setVar]

end ThresholdMarketScale
end FairDivision.FE.Hardness
