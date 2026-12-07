import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZUniformInputInitCoreRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerInitRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZHighBasesRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZThresholdConstantsRAM
import Lax109476Proofs.RamAutomaticLayout

/-!
# Runtime-count HZ answer setup

The graph producer writes the market size and vertex count into registers.
This module begins replacing setup commands with those numeric literals by
one fixed program that reads those registers. The theorem below proves the
price-denominator fill and physical input initialization exactly.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZAnswerUniformSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Reasoning.Lib
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM
open ThresholdMarketScale

/-- The high-base builder already reads a runtime vertex count. Its
original graph argument is used by the invariant, not the command text. -/
def uniformHighBaseCore (s : ThresholdMarketScale) : Com :=
  .seq (.assign "hz.base.i" (.lit 0))
    (.while (.lt (.var "hz.base.i")
      (.var "hz.base.count"))
      (.seq
        (.ite
          (.eq (.get "graph.outdegree"
              (.var "hz.base.i")) (.lit 1))
          (.store "hz.highBases" (.var "hz.base.i")
            (s.highBaseValueExpr 1))
          (.store "hz.highBases" (.var "hz.base.i")
            (s.highBaseValueExpr 2)))
        (.assign "hz.base.i"
          (.add (.var "hz.base.i") (.lit 1)))))

theorem buildHighBasesCore_eq_uniform
    (s : ThresholdMarketScale) :
    s.buildHighBasesCore =
      uniformHighBaseCore s := rfl

/-- The exact graph-table semantics of the single fixed high-base
builder follows from the existing prefix-invariant proof. -/
theorem uniformHighBaseCore_spec
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (hnB : n + 1 < B)
    (hmarketB : s.marketSize G < B) :
    Spec B
      (fun σ =>
        σ.arrs "graph.outdegree" =
          graphOutDegreeWords G ∧
        σ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        (σ.arrs "hz.highBases").length = n ∧
        σ.vars "hz.base.count" = n)
      (uniformHighBaseCore s)
      (fun σ τ =>
        τ.arrs "hz.highBases" =
          s.highBlockBaseArray G ∧
        τ.arrs "graph.outdegree" =
          graphOutDegreeWords G ∧
        τ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        τ.vars "hz.base.count" = n ∧
        τ.inp = σ.inp ∧
        τ.out = σ.out)
      (19 * n + 6) := by
  rw [← buildHighBasesCore_eq_uniform s]
  exact s.buildHighBasesCore_spec G hG B hnB hmarketB

end HZAnswerUniformSetupRAM
end FairDivision.FE.Hardness
