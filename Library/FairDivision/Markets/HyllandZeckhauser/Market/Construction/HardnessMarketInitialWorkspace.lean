import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketPolynomialWordBound
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalFieldSemanticBridge
import Mathlib.Tactic

/-!
# Exact zeroed workspace for the costed FE instance writer

The bounded IMP+ semantics begins with zeroed arrays. Their lengths are
listed here so the fixed writer theorem has a concrete initial state.
The allocation map depends on the decoded graph's market size; a
polynomial constructor for this map, and its transfer to the eventual
TM2 input model, remain separate source obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Physical array lengths for one canonical source graph. -/
def marketWriterExt (a : String) : ℕ :=
  if a = "graph.edges" ∨
      a = "graph.original" ∨
      a = "graph.transpose" then n * n
  else if a = "graph.degree" ∨
      a = "graph.outdegree" ∨
      a = "graph.indegree" ∨
      a = "market.buyerLocal" ∨
      a = "market.goodLocal" ∨
      a = "market.local" then n
  else if a = "market.prefix" ∨
      a = "market.buyerPrefix" ∨
      a = "market.goodPrefix" then n + 1
  else if a = "descriptor.buyerKind" ∨
      a = "descriptor.buyerOwner" ∨
      a = "descriptor.buyerTarget" ∨
      a = "descriptor.goodKind" ∨
      a = "descriptor.goodOwner" ∨
      a = "market.short.buyerKind" ∨
      a = "market.short.buyerOwner" ∨
      a = "market.short.buyerTarget" ∨
      a = "market.short.goodKind" ∨
      a = "market.short.goodOwner" then
        s.marketSize G
  else if a = "cells.buyer.kind" ∨
      a = "cells.buyer.owner" ∨
      a = "cells.buyer.target" ∨
      a = "cells.good.kind" ∨
      a = "cells.good.owner" ∨
      a = "market.tags" then
        s.marketSize G * s.marketSize G
  else 0

theorem marketWriterExt_linear_or_quadratic
    (a : String) :
    s.marketWriterExt G a ≤
      (n + 1) + n * n +
      s.marketSize G +
      s.marketSize G * s.marketSize G := by
  unfold marketWriterExt
  split_ifs <;> omega

include hG in
theorem marketWriterExt_le_polynomial
    (a : String) :
    s.marketWriterExt G a ≤
      (n + 1) + n * n +
      (n * s.perVertexBuyerBound) +
      (n * s.perVertexBuyerBound) *
        (n * s.perVertexBuyerBound) := by
  have hmarket : s.marketSize G ≤ n * s.perVertexBuyerBound := s.marketSize_le_linear G hG
  have hsquare := Nat.mul_le_mul hmarket hmarket
  have hraw := s.marketWriterExt_linear_or_quadratic G a
  exact hraw.trans (Nat.add_le_add (Nat.add_le_add_left hmarket _) hsquare)

include hG in
theorem marketWriter_init_workspace
    (tail : List ℕ) :
    s.GraphWordWorkspace G
      (initEnv (s.marketWriterExt G)
        (bitWords (thresholdGraphBits G) ++ tail)) := by
  rcases s.globalBlockFields_lengths G hG with
    ⟨hbk, hbo, hbt, hgk, hgo⟩
  unfold GraphWordWorkspace
    MarketScratchCapacities
    MarketGlobalArrayLengths
    FlatDescriptorLengths
  simp [initEnv, marketWriterExt,
    hbk, hbo, hbt, hgk, hgo]

theorem marketWriter_initial_run
    (tail : List ℕ) :
    ∃ τ, Run (s.marketWriterWordBound G)
      s.marketReductionProgram
      (initEnv (s.marketWriterExt G)
        (bitWords (thresholdGraphBits G) ++ tail))
      τ (s.marketWriterPolynomialCost (n := n)) ∧
      τ.inp = tail ∧
      τ.out = bitWords
        (FairDivision.FE.rationalInstanceBits
          (s.marketValueFinOffset G hG)) := by
  let σ := initEnv (s.marketWriterExt G)
    (bitWords (thresholdGraphBits G) ++ tail)
  have hpre : σ.inp =
      bitWords (thresholdGraphBits G) ++ tail ∧
      s.GraphWordWorkspace G σ :=
    ⟨rfl, s.marketWriter_init_workspace G hG tail⟩
  obtain ⟨τ, hr, hinτ, houtτ⟩ :=
    (s.marketReductionProgram_bounded_spec G hG tail)
      σ hpre
  exact ⟨τ, hr, hinτ,
    by simpa [σ, initEnv] using houtτ⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
