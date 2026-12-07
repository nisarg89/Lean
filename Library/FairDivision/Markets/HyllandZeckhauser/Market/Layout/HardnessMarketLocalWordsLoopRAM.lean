import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalWordsStepRAM
import Mathlib.Tactic

/-!
# Costed FE local market-population arrays

This counted pass produces the exact numeric buyer and listed-good
block sizes for every source vertex.  It reads only the graph-derived
degree arrays and writes the two local-population arrays consumed by
the prefix scans.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketLocalWordsLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketLocalWordsStepRAM
open MarketLocalCountExpr
open MarketLocalDegreesLoadRAM MarketLocalCountsAssignRAM MarketLocalWordsStoreRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def LocalWordsInvariant (ρ : Env) : Prop :=
  PrefixFilled
    (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))
    (ρ.arrs "market.buyerLocal") (ρ.vars "market.v") ∧
  PrefixFilled
    (s.goodLocalWords (n := n) (graphOutDegreeWords G))
    (ρ.arrs "market.goodLocal") (ρ.vars "market.v") ∧
  ρ.arrs "graph.indegree" = graphInDegreeWords G ∧
  ρ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
  ρ.vars "market.count" = n

/-- Initialize the vertex cursor and visit all source vertices. -/
def buildLocalWords : Com :=
  .seq (.assign "market.v" (.lit 0))
    (.while (.lt (.var "market.v") (.var "market.count"))
      (buildLocalWordsStep s))

include hG in
theorem buildLocalWords_spec
    (B : ℕ) (hnB : n < B) (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B) :
    Spec B
      (fun σ =>
        σ.arrs "graph.indegree" = graphInDegreeWords G ∧
        σ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        (σ.arrs "market.buyerLocal").length = n ∧
        (σ.arrs "market.goodLocal").length = n ∧
        σ.vars "market.count" = n)
      (buildLocalWords s)
      (fun σ τ =>
        τ.arrs "market.buyerLocal" =
          s.buyerLocalWords (n := n)
            (graphInDegreeWords G) (graphOutDegreeWords G) ∧
        τ.arrs "market.goodLocal" =
          s.goodLocalWords (n := n) (graphOutDegreeWords G) ∧
        τ.arrs "graph.indegree" = graphInDegreeWords G ∧
        τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        τ.vars "market.v" = n ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((6 + (2 + (buyerCountExpr s).size +
        (goodCountExpr s).size) + 14) * n + 6) := by
  let I := LocalWordsInvariant s G
  let Kb := 6 + (2 + (buyerCountExpr s).size +
    (goodCountExpr s).size) + 10
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "market.v" < n)
      (buildLocalWordsStep s)
      (fun ρ υ => I υ ∧
        υ.vars "market.v" = ρ.vars "market.v" + 1)
      Kb := by
    intro ρ ⟨⟨hbp, hgp, hin, hout, hcount⟩, hlt⟩
    let v : Fin n := ⟨ρ.vars "market.v", hlt⟩
    obtain ⟨υ, hr, hbpυ, hgpυ,
      hvυ, hinυ, houtυ, _, _⟩ :=
      buildLocalWordsStep_run s G hG v B
        hnB hB3 hUniform ρ rfl hin hout hbp hgp
    have hcountυ : υ.vars "market.count" = n := by
      rw [hr.frame_var "market.count" (by
        change "market.count" ∉ ["market.indeg", "market.outdeg", "market.bcount",
          "market.gcount", "market.v"]
        decide)]
      exact hcount
    refine ⟨υ, by simpa [Kb] using hr, ?_, ?_⟩
    · exact ⟨by simpa [v, hvυ] using hbpυ,
        by simpa [v, hvυ] using hgpυ,
        hinυ, houtυ, hcountυ⟩
    · simpa [v] using hvυ
  have hle : ∀ ρ, I ρ → ρ.vars "market.v" ≤ n := by
    intro ρ hI
    have h := hI.1.2.1
    simpa [s.buyerLocalWords_length] using h
  have hcount : ∀ ρ, I ρ →
      ρ.vars "market.count" = n :=
    fun _ hI => hI.2.2.2.2
  have hloop := Spec.forRangeZero
    "market.v" "market.count" I n Kb
    hnB hle hcount hstep
  intro σ ⟨hin, hout, hbuyerLen, hgoodLen,
    hcountσ⟩
  have hpre : I (σ.setVar "market.v" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hlen :
          (σ.arrs "market.buyerLocal").length =
            (s.buyerLocalWords (n := n)
              (graphInDegreeWords G)
              (graphOutDegreeWords G)).length := by
        simpa [s.buyerLocalWords_length] using hbuyerLen
      simpa [I, Env.setVar] using
        (PrefixFilled.zero
          (s.buyerLocalWords (n := n)
            (graphInDegreeWords G)
            (graphOutDegreeWords G))
          (σ.arrs "market.buyerLocal") hlen)
    · have hlen :
          (σ.arrs "market.goodLocal").length =
            (s.goodLocalWords (n := n)
              (graphOutDegreeWords G)).length := by
        simpa [s.goodLocalWords_length] using hgoodLen
      simpa [I, Env.setVar] using
        (PrefixFilled.zero
          (s.goodLocalWords (n := n) (graphOutDegreeWords G))
          (σ.arrs "market.goodLocal") hlen)
    · simpa [I, Env.setVar] using hin
    · simpa [I, Env.setVar] using hout
    · simpa [I, Env.setVar] using hcountσ
  obtain ⟨τ, hr, hIτ, hvτ⟩ := hloop σ hpre
  have hbuyer : τ.arrs "market.buyerLocal" =
      s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G) := by
    apply PrefixFilled.finish
    simpa only [hvτ, s.buyerLocalWords_length]
      using hIτ.1
  have hgood : τ.arrs "market.goodLocal" =
      s.goodLocalWords (n := n) (graphOutDegreeWords G) := by
    apply PrefixFilled.finish
    simpa only [hvτ, s.goodLocalWords_length]
      using hIτ.2.1
  refine ⟨τ, ?_, hbuyer, hgood,
    hIτ.2.2.1, hIτ.2.2.2.1,
    hvτ, ?_, ?_⟩
  · simpa [buildLocalWords, Kb, Nat.add_assoc] using hr
  · exact hr.frame_inp (by
      simp [buildLocalWordsStep, loadLocalDegrees, assignLocalCounts, storeLocalWords, Com.reads])
  · exact hr.out_eq (by
      simp [buildLocalWordsStep, loadLocalDegrees, assignLocalCounts, storeLocalWords, Com.NoWrite])

end MarketLocalWordsLoopRAM
end FairDivision.FE.Hardness
