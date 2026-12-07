import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketVertexCostBound
import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFixedProgramSpec
import Mathlib.Tactic

/-!
# Explicit polynomial instruction allowance for the fixed FE writer

At fixed market scale, the local role populations and role-expression
syntax are constants. The only graph-dependent vertex-body cost is a
bounded neighbor scan of length linear in the vertex count. This file
substitutes that allowance into the full graph reader and market
emitter.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- This is polynomial in `n` for every fixed `s`. -/
def marketWriterPolynomialCost : ℕ :=
  ((9 * (Nat.size n + 1) + 8) +
    (25 * Nat.size n + 22) + 2 + 4) +
    s.graphReadEmitEnvelope (n := n)
      (s.marketVertexCostBound (n := n) + 4)

include hG in
theorem fixedWriterCost_le_polynomial :
    (((9 * (Nat.size n + 1) + 8) +
      (25 * Nat.size n + 22) + 2 + 4) +
      s.readGraphEmitCost G) ≤
      s.marketWriterPolynomialCost (n := n) := by
  unfold marketWriterPolynomialCost
  exact Nat.add_le_add_left
    (s.readGraphEmitCost_le_envelope G hG
      (s.marketVertexCostBound (n := n) + 4)
      (s.marketVertexUniformCost_le_bound G hG)) _

theorem marketReductionProgram_polynomial_spec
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
        σ.inp = LiteralBitEmitterRAM.bitWords
          (thresholdGraphBits G) ++ tail ∧
        s.GraphWordWorkspace G σ)
      s.marketReductionProgram
      (fun σ τ =>
        τ.inp = tail ∧
        τ.out = σ.out ++ LiteralBitEmitterRAM.bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      (s.marketWriterPolynomialCost (n := n)) := by
  intro σ hσ
  obtain ⟨τ, hr, hinτ, houtτ⟩ :=
    (s.marketReductionProgram_spec G hG B
      hbinaryB hGraphB hB6 hUniform
      hmarketB hmarketSquareB hwireTwo tail)
      σ hσ
  exact ⟨τ,
    hr.mono (s.fixedWriterCost_le_polynomial G hG),
    hinτ, houtτ⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
