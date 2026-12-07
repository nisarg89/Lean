import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerCountRegistersRAM

/-!
# Fixed market-prefix to HZ-answer count setup

The final buyer-prefix entry is the full market size. This two-command
program loads that entry and installs all parser and vertex counts.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZAnswerCountsFromPrefixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open ThresholdMarketScale HZAnswerCountRegistersRAM

/-- This program is independent of the source graph and market size. -/
def loadHZAnswerCounts : Com :=
  .seq
    (.assign "market.size"
      (.get "market.buyerPrefix"
        (.var "market.count")))
    initializeHZAnswerCounts

/-- The prefix bridge supplies the exact runtime counts needed by the
fixed all-word HZ answer machine. -/
theorem loadHZAnswerCounts_spec
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)
    (B : ℕ)
    (hnB : n < B)
    (hAB : s.marketSize G < B)
    («hA²B» : s.marketSize G * s.marketSize G < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.vars "market.count" = n ∧
        σ.arrs "market.buyerPrefix" =
          s.buyerBlockPrefixWords G)
      loadHZAnswerCounts
      (fun σ τ =>
        τ.vars "hz.price.count" = s.marketSize G ∧
        τ.vars "hz.base.count" = n ∧
        τ.vars "answer.count" = n ∧
        τ.vars "hz.alloc.count" =
          s.marketSize G * s.marketSize G ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧
        τ.out = σ.out)
      13 := by
  intro σ ⟨hgraph, hcount, hprefix⟩
  obtain ⟨υ, hload, hsizeυ, _, harrυ,
    hinpυ, houtυ⟩ :=
    s.loadMarketSize_run G B hnB hAB
      σ hcount hprefix
  have hgraphυ : υ.vars "graph.n" = n := by
    rw [hload.frame_var "graph.n" (by decide)]
    exact hgraph
  obtain ⟨τ, hcounts, hprice, hbase,
    hanswer, halloc, hinpτ,
    houtτ, harrτ⟩ :=
    initializeHZAnswerCounts_spec
      B n (s.marketSize G)
      hnB hAB «hA²B» υ
      ⟨hgraphυ, hsizeυ⟩
  refine ⟨τ, ?_, hprice, hbase,
    hanswer, halloc, ?_, ?_, ?_⟩
  · simpa [loadHZAnswerCounts, loadMarketSize,
      Nat.add_assoc] using hload.seq hcounts
  · exact harrτ.trans harrυ
  · exact hinpτ.trans hinpυ
  · exact houtτ.trans houtυ

end HZAnswerCountsFromPrefixRAM
end FairDivision.FE.Hardness
