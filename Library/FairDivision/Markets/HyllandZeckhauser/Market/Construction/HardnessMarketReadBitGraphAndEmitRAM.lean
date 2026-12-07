import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBitGraphHeaderRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketReadHeaderAndEmitRAM
import Mathlib.Tactic

/-!
# Public graph bits to the exact FE market bits

The complete physical producer now reads the canonical unary/binary
graph header, consumes its dense adjacency bits, and emits the public
rational FE instance word. The program's source syntax is uniform once
the graph-dependent local commands are replaced by their separately
staged syntactic-uniformity theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr
open GraphBitHeaderRAM MarketArrayLengthFrame
open LiteralBitEmitterRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

theorem GraphWordWorkspace_of_run
    {B : ℕ} {c : Com} {σ τ : Env} {K : ℕ}
    (hr : Run B c σ τ K)
    (hw : s.GraphWordWorkspace G σ) :
    s.GraphWordWorkspace G τ := by
  rcases hw with
    ⟨he, ho, ht, hd, hod, hid,
      hbl, hgl, hl, hp, hbp, hgp,
      hs, hg, hf, htags⟩
  have hlen (a : String) (k : ℕ)
      (h : (σ.arrs a).length = k) :
      (τ.arrs a).length = k :=
    (MarketArrayLengthFrame.Run.array_length hr a).trans h
  have hs' : s.MarketScratchCapacities G τ :=
    s.MarketScratchCapacities_of_run G hr hs
  have hg' : s.MarketGlobalArrayLengths G τ := by
    rcases hg with ⟨a, b, c, d, e⟩
    exact ⟨hlen _ _ a, hlen _ _ b, hlen _ _ c,
      hlen _ _ d, hlen _ _ e⟩
  have hf' : s.FlatDescriptorLengths G τ := by
    rcases hf with ⟨a, b, c, d, e⟩
    exact ⟨hlen _ _ a, hlen _ _ b, hlen _ _ c,
      hlen _ _ d, hlen _ _ e⟩
  exact ⟨hlen _ _ he, hlen _ _ ho,
    hlen _ _ ht, hlen _ _ hd,
    hlen _ _ hod, hlen _ _ hid,
    hlen _ _ hbl, hlen _ _ hgl,
    hlen _ _ hl, hlen _ _ hp,
    hlen _ _ hbp, hlen _ _ hgp,
    hs', hg', hf', hlen _ _ htags⟩

def readBitGraphAndEmitMarket : Com :=
  .seq readBitGraphHeader (s.readGraphAndEmitMarket (n := n))

theorem readBitGraphAndEmitMarket_spec
    (B : ℕ)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
    (hB6 : 6 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
      s.marketSize G * s.marketSize G < B)
    (hwireTwo : s.wireMultiplicity * 2 < B)
    (tail : List ℕ) :
    Spec B
      (fun σ =>
        σ.inp = bitWords (thresholdGraphBits G) ++ tail ∧
        s.GraphWordWorkspace G σ)
      (s.readBitGraphAndEmitMarket (n := n))
      (fun σ τ =>
        τ.inp = tail ∧
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      (((9 * (Nat.size n + 1) + 8) +
        (25 * Nat.size n + 22) + 2 + 4) +
        s.readGraphEmitCost G) := by
  intro σ ⟨hin, hw⟩
  have hprefix : σ.inp =
      bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
        (graphEdgeWords G ++ tail) := by
    rw [hin, graphInputWord_eq_header_append_edges]
    simp [List.append_assoc]
  obtain ⟨υ, hrHeader, hn, hcount,
    hinυ, houtυ⟩ :=
    readBitGraphHeader_spec n B
      (graphEdgeWords G ++ tail)
      hbinaryB hGraphB σ hprefix
  have hwυ : s.GraphWordWorkspace G υ :=
    s.GraphWordWorkspace_of_run G hrHeader hw
  rcases hwυ with
    ⟨he, ho, ht, hd, hod, hid,
      hbl, hgl, hl, hp, hbp, hgp,
      hs, hg, hf, htags⟩
  have hEmit : Spec B
      (fun ρ =>
        ρ.vars "graph.n" = n ∧
        ρ.vars "graph.count" = n * n ∧
        ρ.inp = graphEdgeWords G ++ tail ∧
        (ρ.arrs "graph.edges").length = n * n ∧
        (ρ.arrs "graph.original").length = n * n ∧
        (ρ.arrs "graph.transpose").length = n * n ∧
        (ρ.arrs "graph.degree").length = n ∧
        (ρ.arrs "graph.outdegree").length = n ∧
        (ρ.arrs "graph.indegree").length = n ∧
        (ρ.arrs "market.buyerLocal").length = n ∧
        (ρ.arrs "market.goodLocal").length = n ∧
        (ρ.arrs "market.local").length = n ∧
        (ρ.arrs "market.prefix").length = n + 1 ∧
        (ρ.arrs "market.buyerPrefix").length = n + 1 ∧
        (ρ.arrs "market.goodPrefix").length = n + 1 ∧
        s.MarketScratchCapacities G ρ ∧
        s.MarketGlobalArrayLengths G ρ ∧
        s.FlatDescriptorLengths G ρ ∧
        (ρ.arrs "market.tags").length =
          s.marketSize G * s.marketSize G)
      (s.readGraphAndEmitMarket (n := n))
      (fun ρ τ =>
        τ.inp = tail ∧
        τ.out = ρ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      (s.readGraphEmitCost G) := by
    simpa only [readGraphEmitCost] using
      (s.readGraphAndEmitMarket_spec G hG B
        hGraphB hB6 hUniform hmarketB
        hmarketSquareB hwireTwo tail)
  obtain ⟨τ, hrEmit, hinτ, houtτ⟩ :=
    hEmit υ ⟨hn, hcount, hinυ,
      he, ho, ht, hd, hod, hid,
      hbl, hgl, hl, hp, hbp, hgp,
      hs, hg, hf, htags⟩
  refine ⟨τ, ?_, hinτ, ?_⟩
  · simpa [readBitGraphAndEmitMarket]
      using hrHeader.seq hrEmit
  · simpa only [houtυ] using houtτ

end ThresholdMarketScale
end FairDivision.FE.Hardness
