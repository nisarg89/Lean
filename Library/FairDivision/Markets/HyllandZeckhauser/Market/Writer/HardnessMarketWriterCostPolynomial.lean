import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketPhysicalWriterRAM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketInputLengthRuntime
import Complexitylib.Asymptotics
import Mathlib.Tactic

/-!
# A literal polynomial for the fixed graph-to-market writer

Every source-language loop bound in the graph-to-market writer is a
polynomial in the graph dimension at fixed market scale. The only
nonpolynomial-looking expression is `Nat.size n`, bounded by `n+1`.
These polynomial expressions mirror the charged source command; they
do not assert a zero-cost semantic conversion.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Polynomial LiteralBitEmitterRAM MarketWireRankRAM MarketLocalCountExpr MarketFlatSourceIndexRAM

variable (s : ThresholdMarketScale)

private noncomputable def graphTablesPoly (v : Polynomial ℕ) :
    Polynomial ℕ :=
  (((C 12 * (v * v) + C 10) +
    (C 2 + ((C 17 * v + C 19) * v + C 6) +
      C 2 + (C 12 * v + C 6)) +
    (C 4 + (C 28 * (v * v) + C 6) +
      C 4 + (C 12 * (v * v) + C 6)) +
    (C 2 + ((C 17 * v + C 19) * v + C 6) +
      C 2 + (C 12 * v + C 6))) +
    (((C 6 + (C 2 + C ((buyerCountExpr s).size) +
      C ((goodCountExpr s).size)) + C 14) * v + C 6) +
      (C 2 + (C 12 * v + C 6) +
        (C 16 * v + C 11) + C 4 +
        (C 12 * (v + 1) + C 6)) +
      (C 2 + (C 12 * v + C 6) +
        (C 16 * v + C 11) + C 4 +
        (C 12 * (v + 1) + C 6))))

private noncomputable def wireTargetPoly (v : Polynomial ℕ) :
    Polynomial ℕ :=
  C (1 + wireRankExpr.size) +
    (C 57 * v + C 8) + C 3 + C 4 + C 4

private noncomputable def vertexCostPoly (v : Polynomial ℕ) :
    Polynomial ℕ :=
  C (400 * (s.perVertexBuyerBound + 1) +
    20 * s.allGroupExpressionSizes) +
    (wireTargetPoly v + C 4) *
      C (s.wireMultiplicity * 2) +
    C ((buyerCountExpr s).size +
      (goodCountExpr s).size + 100)

private noncomputable def expansionPoly (M : Polynomial ℕ) :
    Polynomial ℕ :=
  C 3 *
      (((C (11 + (sourceIndexExpr .row).size) +
          C 4) * (M * M)) + C 6) +
  C 2 *
      (((C (11 + (sourceIndexExpr .column).size) +
          C 4) * (M * M)) + C 6)

private noncomputable def graphReadEmitPoly
    (v body : Polynomial ℕ) : Polynomial ℕ :=
  let M := v * C s.perVertexBuyerBound
  (C 12 * (v * v) + C 6) +
    (C 2 + (((((graphTablesPoly s v +
      (C 12 * (v * v) + C 10)) + C 3) +
      (((body + C 4) * v + C 6) +
        (C 22 * M + C 22 +
          C 5 * (C 12 * M + C 6)))) + C 4) +
      expansionPoly M) +
      (((C (4 * MarketNumericDecision.marketDecision.height + 28) +
        C (20 + 2 * threeValueEntryBitBudget)) *
          (M * M)) + C 80 * M + C 64))

/-- Polynomial expression obtained from the charged source cost by
replacing the binary-size term with `n+1`. -/
noncomputable def marketWriterCostPolynomial : Polynomial ℕ :=
  let v := X
  (C 9 * (v + 1) + C 8) +
    (C 25 * (v + 1) + C 22) + C 2 + C 4 +
    graphReadEmitPoly s v
      (vertexCostPoly s v + C 4)

/-- Exact evaluation of the syntactic polynomial envelope. -/
theorem marketWriterCostPolynomial_eval (n : ℕ) :
    (s.marketWriterCostPolynomial).eval n =
      ((9 * (n + 1) + 8) +
        (25 * (n + 1) + 22) + 2 + 4) +
      s.graphReadEmitEnvelope (n := n)
        (s.marketVertexCostBound (n := n) + 4) := by
  simp [marketWriterCostPolynomial, graphReadEmitPoly,
    graphTablesPoly, graphMarketTablesCost,
    vertexCostPoly, marketVertexCostBound,
    wireTargetPoly, wireTargetStepCost,
    expansionPoly, expansionCost,
    graphReadEmitEnvelope, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] <;> ring_nf <;> simp

/-- The actual source count is below the displayed polynomial. -/
theorem marketWriterCost_le_polynomial (n : ℕ) :
    s.marketWriterPolynomialCost (n := n) ≤
      (s.marketWriterCostPolynomial).eval n := by
  rw [s.marketWriterCostPolynomial_eval]
  unfold marketWriterPolynomialCost
  have hsize := Lax109476Proofs.RationalSizeBounds.size_le_self n
  gcongr <;> omega

/-- Evaluation is monotone because this polynomial is built only
from natural constants, addition, and multiplication. -/
theorem marketWriterCostPolynomial_mono
    {a b : ℕ} (hab : a ≤ b) :
    (s.marketWriterCostPolynomial).eval a ≤
      (s.marketWriterCostPolynomial).eval b :=
  Complexity.polynomial_eval_mono_nat s.marketWriterCostPolynomial hab

/-- Physical framing adds three source steps. -/
noncomputable def physicalMarketWriterTimePolynomial :
    Polynomial ℕ :=
  C 3 + s.marketWriterCostPolynomial

theorem physicalMarketWriterTimePolynomial_bound
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    3 + s.marketWriterPolynomialCost (n := n) ≤
      (s.physicalMarketWriterTimePolynomial).eval
        (bitWords (thresholdGraphBits G)).length := by
  have hn : n ≤ (thresholdGraphBits G).length :=
    thresholdGraphBits_vertex_le_length G
  have hmono :
      s.marketWriterPolynomialCost (n := n) ≤
        s.marketWriterPolynomialCost
          (n := (bitWords (thresholdGraphBits G)).length) :=
    s.marketWriterPolynomialCost_mono (by simpa [bitWords] using hn)
  have hpoly := s.marketWriterCost_le_polynomial
    (bitWords (thresholdGraphBits G)).length
  simp only [physicalMarketWriterTimePolynomial,
    Polynomial.eval_add, Polynomial.eval_C]
  omega

end ThresholdMarketScale
end FairDivision.FE.Hardness
