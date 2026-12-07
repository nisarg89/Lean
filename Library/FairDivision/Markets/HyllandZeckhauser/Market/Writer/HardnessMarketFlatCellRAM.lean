import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatDescriptorReaderRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagCellStoreRAM

/-!
# One complete costed FE market-array cell

This command reads all five flat descriptor fields, executes the fixed
six-role equality tree, and stores the exact three-value tag in the
row-major target array. It is the body used by the outer array loop.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketFlatCellRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketNumericDecision
open MarketFlatDescriptorReaderRAM
open MarketTagCellStoreRAM
open MarketTagDecisionCompilerRAM

def buildCell (a : String) : Com :=
  .seq loadCellDescriptors (selectAndStoreTag a)

theorem buildCell_run {n : ℕ}
    (B : ℕ) (hB : 6 < B) (hnB : n < B)
    (a : String) (i : ℕ)
    (b : BuyerTagDescriptor n) (g : GoodTagDescriptor n)
    (hbk : b.kind ≤ 5) (hgk : g.kind ≤ 5)
    (σ : Env) (hi : σ.vars "market.cell" = i)
    (hiB : i < B)
    (hcell : DescriptorArrayCell b g i σ)
    (harr : i < (σ.arrs a).length) :
    ∃ υ, Run B (buildCell a) σ υ
        (4 * marketDecision.height + 20) ∧
      υ.arrs a =
        (σ.arrs a).set i (numericMarketTag b g) ∧
      υ.vars "market.cell" = i ∧
      υ.out = σ.out := by
  obtain ⟨τ, hread, hdesc, hiτ, harrτ, houtτ⟩ :=
    loadCellDescriptors_run B i hB hnB b g
      hbk hgk σ hi hiB hcell
  have hiArrτ : i < (τ.arrs a).length := by
    rw [harrτ]
    exact harr
  obtain ⟨υ, hstore, htags, hiυ, houtυ⟩ :=
    selectAndStoreTag_run B hB hnB a i b g
      hbk hgk τ hdesc hiτ hiB hiArrτ
  refine ⟨υ, ?_, ?_, hiυ, ?_⟩
  · change Run B (loadCellDescriptors.seq (selectAndStoreTag a)) σ υ
      (4 * marketDecision.height + 20)
    exact (hread.seq hstore).mono (by omega)
  · simpa [harrτ] using htags
  · exact houtυ.trans houtτ

end MarketFlatCellRAM
end FairDivision.FE.Hardness
