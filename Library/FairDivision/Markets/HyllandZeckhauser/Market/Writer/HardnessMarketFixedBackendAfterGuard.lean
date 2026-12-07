import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFixedProgram
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketGraphToWordClosedRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketPolynomialWordBound
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketPolynomialReadCost
import Mathlib.Tactic

/-!
# Fixed market backend after graph admissibility is checked

The all-word graph reader and degree guard can leave a canonical dense
edge array plus the market workspace. The remaining market writer has
one graph-independent instruction sequence. This contract isolates that
backend so the guard can be shared with the HZ answer decoder.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open MarketLocalCountExpr

variable (s : ThresholdMarketScale)

/-- One fixed backend chosen from a singleton admissible graph. -/
def fixedMarketBackend : Com :=
  s.graphToMarketWord (n := 1)

theorem fixedMarketBackend_eq
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    s.fixedMarketBackend =
      s.graphToMarketWord (n := n) := by
  exact s.graphToMarketWord_cross_dimension
    singletonLoopGraph G
    singletonLoopGraph_admissible hG

/-- Exact instance bits from any ready, admissible graph. The source
program contains neither graph literals nor dimension literals. -/
theorem fixedMarketBackend_spec
    {n B : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible)
    (hGraphB : n * n + n + 1 < B)
    (hB6 : 6 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
      s.marketSize G * s.marketSize G < B)
    (hwireTwo : s.wireMultiplicity * 2 < B) :
    Spec B
      (fun σ =>
        s.GraphMarketReadyInput G σ ∧
        s.MarketScratchCapacities G σ ∧
        s.MarketGlobalArrayLengths G σ ∧
        s.FlatDescriptorLengths G σ ∧
        (σ.arrs "market.tags").length =
          s.marketSize G * s.marketSize G)
      s.fixedMarketBackend
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      ((((((graphMarketTablesCost s n +
        (12 * (n * n) + 10)) + 3) +
        (((s.marketVertexUniformCost G + 4) * n + 6) +
          (22 * s.balancingGoodsCount G + 22 +
            5 * (12 * s.marketSize G + 6)))) + 4) +
        expansionCost (s.marketSize G)) +
        (((4 * MarketNumericDecision.marketDecision.height + 28) +
          (20 + 2 * threeValueEntryBitBudget)) *
            (s.marketSize G * s.marketSize G) +
          80 * (s.marketSize G).size + 64)) := by
  rw [s.fixedMarketBackend_eq G hG]
  exact s.graphToMarketWord_spec_closed G hG B
    hGraphB hB6 hUniform hmarketB hmarketSquareB hwireTwo

/-- The backend's charged instruction count is bounded by the same
fixed-scale polynomial already used for the complete writer. -/
theorem fixedMarketBackendCost_le_polynomial
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    (((((graphMarketTablesCost s n +
      (12 * (n * n) + 10)) + 3) +
      (((s.marketVertexUniformCost G + 4) * n + 6) +
        (22 * s.balancingGoodsCount G + 22 +
          5 * (12 * s.marketSize G + 6)))) + 4) +
      expansionCost (s.marketSize G)) +
      (((4 * MarketNumericDecision.marketDecision.height + 28) +
        (20 + 2 * threeValueEntryBitBudget)) *
          (s.marketSize G * s.marketSize G) +
        80 * (s.marketSize G).size + 64) ≤
      s.marketWriterPolynomialCost (n := n) := by
  have hvertex :=
    s.marketVertexUniformCost_le_bound G hG
  have henvelope :=
    s.readGraphEmitCost_le_envelope G hG
      (s.marketVertexCostBound (n := n) + 4)
      hvertex
  unfold readGraphEmitCost at henvelope
  unfold marketWriterPolynomialCost
  omega

end ThresholdMarketScale
end FairDivision.FE.Hardness
