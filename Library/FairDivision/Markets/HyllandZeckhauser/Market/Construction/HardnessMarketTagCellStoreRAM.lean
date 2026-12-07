import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericDecision

/-!
# Costed FE graph-to-tag cell store

Once the two descriptor records are in five scalar registers, the fixed
decision tree writes the exact valuation tag into a preallocated market
array. This leaf charges the complete branch path and the bounded array
write. The outer row-major traversal is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketTagCellStoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketNumericDecision MarketTagDecisionCompilerRAM

theorem numericMarketTag_le_two {n : ℕ}
    (b : BuyerTagDescriptor n) (g : GoodTagDescriptor n) :
    numericMarketTag b g ≤ 2 := by
  unfold numericMarketTag
  split_ifs <;> omega

/-- The fixed per-cell program reads the loaded descriptors and stores
the selected tag at the current matrix position. -/
def selectAndStoreTag (a : String) : Com :=
  .seq marketDecision.compile
    (.store a (.var "market.cell") (.var "entry.tag"))

theorem selectAndStoreTag_run {n : ℕ}
    (B : ℕ) (hB : 6 < B) (hnB : n < B)
    (a : String) (i : ℕ)
    (b : BuyerTagDescriptor n) (g : GoodTagDescriptor n)
    (hbk : b.kind ≤ 5) (hgk : g.kind ≤ 5)
    (σ : Env)
    (hσ : DescriptorRegisters b g σ)
    (hi : σ.vars "market.cell" = i)
    (hiB : i < B)
    (harr : i < (σ.arrs a).length) :
    ∃ υ, Run B (selectAndStoreTag a) σ υ
        (4 * marketDecision.height + 5) ∧
      υ.arrs a =
        (σ.arrs a).set i (numericMarketTag b g) ∧
      υ.vars "market.cell" = i ∧
      υ.out = σ.out := by
  obtain ⟨τ, hr, htag, harrτ, houtτ⟩ :=
    marketDecision_run B hB hnB b g hbk hgk σ hσ
  have hiτ : τ.vars "market.cell" = i := by
    rw [hr.frame_var "market.cell" (by decide)]
    exact hi
  have hiτB : τ.vars "market.cell" < B := by
    simpa only [hiτ] using hiB
  have hidx : (Expr.var "market.cell").evalB B τ = some i := by
    simpa only [hiτ] using
      (evalB_var (B := B) (σ := τ)
        (x := "market.cell") hiτB)
  have htagB : numericMarketTag b g < B := by
    have ht := numericMarketTag_le_two b g
    omega
  have hval : (Expr.var "entry.tag").evalB B τ =
      some (numericMarketTag b g) := by
    have hreg : τ.vars "entry.tag" < B := by
      simpa only [htag] using htagB
    simpa only [htag] using
      (evalB_var (B := B) (σ := τ)
        (x := "entry.tag") hreg)
  have hlen : i < (τ.arrs a).length := by
    rw [harrτ]
    exact harr
  let υ := τ.setArr a i (numericMarketTag b g)
  have hs : Run B
      (.store a (.var "market.cell") (.var "entry.tag"))
      τ υ 3 := by
    simpa [υ, Expr.size] using (Run.store hidx hval hlen)
  refine ⟨υ, ?_, ?_, ?_, ?_⟩
  · simpa [selectAndStoreTag] using (hr.seq hs)
  · simp [υ, Env.setArr, harrτ]
  · simpa [υ] using hiτ
  · simpa [υ] using houtτ

end MarketTagCellStoreRAM
end FairDivision.FE.Hardness
