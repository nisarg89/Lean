import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketInitialWorkspace
import Mathlib.Tactic

/-!
# Instance-writer resources as functions of the source bit length

The dense source word contains every vertex in its adjacency field.
Monotonicity therefore converts the fixed-scale graph-size cost and
word bounds to bounds in the ordinary input length.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketLocalCountExpr

variable (s : ThresholdMarketScale)

/-- The explicit fixed-scale expression from the RAM proof. -/
def marketWriterInputCost (L : ℕ) : ℕ :=
  s.marketWriterPolynomialCost (n := L)

/-- The explicit word limit after replacing graph size by bit length. -/
def marketWriterInputWordLimit (L : ℕ) : ℕ :=
  4 * (L + 1) + (L * L + L + 1) + 7 +
    uniformCountBound s +
    L * s.perVertexBuyerBound +
    (L * s.perVertexBuyerBound) *
      (L * s.perVertexBuyerBound) +
    s.wireMultiplicity * 2

theorem marketWriterPolynomialCost_mono
    {n m : ℕ} (h : n ≤ m) :
    s.marketWriterPolynomialCost (n := n) ≤
      s.marketWriterPolynomialCost (n := m) := by
  have hsize : Nat.size n ≤ Nat.size m :=
    Nat.size_le_size h
  unfold marketWriterPolynomialCost
    graphReadEmitEnvelope
    marketVertexCostBound
    graphMarketTablesCost
    wireTargetStepCost
    expansionCost
  dsimp only
  gcongr
  all_goals first | exact h | exact hsize

theorem marketWriterWordLimit_mono
    {n m : ℕ} (h : n ≤ m) :
    s.marketWriterInputWordLimit n ≤
      s.marketWriterInputWordLimit m := by
  unfold marketWriterInputWordLimit
  gcongr
  all_goals exact h

variable {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible)

theorem marketWriterCost_le_inputCost :
    s.marketWriterPolynomialCost (n := n) ≤
      s.marketWriterInputCost
        (thresholdGraphBits G).length := by
  unfold marketWriterInputCost
  exact s.marketWriterPolynomialCost_mono
    (thresholdGraphBits_vertex_le_length G)

include hG in
theorem marketWriterWordBound_le_inputLimit :
    s.marketWriterWordBound G ≤
      s.marketWriterInputWordLimit
        (thresholdGraphBits G).length := by
  have hsource : s.marketWriterWordBound G ≤ s.marketWriterInputWordLimit n :=
    s.marketWriterWordBound_le_polynomial G hG
  have hn := thresholdGraphBits_vertex_le_length G
  have hmono := s.marketWriterWordLimit_mono hn
  exact hsource.trans hmono

end ThresholdMarketScale
end FairDivision.FE.Hardness
