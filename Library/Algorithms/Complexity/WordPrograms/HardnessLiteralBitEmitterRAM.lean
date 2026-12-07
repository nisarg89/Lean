import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterCoreRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketLiteralCodes
import Lax808846Proofs.Reasoning

/-!
# Costed emission of the three fixed market-entry codes

The FE instance format is a Boolean bitstream. IMP+ writes natural-number
words, with Boolean `false` represented by `0` and `true` by `1`. This leaf
establishes the exact output and cost for a *fixed* literal bit string. It is
used at the three constant valuation-code branches of the market writer;
its recursion does not create a data-dependent program.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace LiteralBitEmitterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The three market-entry writers are fixed programs independent of the
number of buyers, goods, or source-graph vertices. -/
def emitZeroEntry : Com :=
  emitLiteralBits (FairDivision.FE.rationalEntryBits 0)

def emitHalfEntry : Com :=
  emitLiteralBits (FairDivision.FE.rationalEntryBits (1 / 2))

def emitOneEntry : Com :=
  emitLiteralBits (FairDivision.FE.rationalEntryBits 1)

theorem emitZeroEntry_run (B : ℕ) (hB : 1 < B) (σ : Env) :
    ∃ τ, Run B emitZeroEntry σ τ
        (2 * (FairDivision.FE.rationalEntryBits 0).length + 1) ∧
      τ.out = σ.out ++
        bitWords (FairDivision.FE.rationalEntryBits 0) := by
  exact emitLiteralBits_run B hB _ σ

theorem emitHalfEntry_run (B : ℕ) (hB : 1 < B) (σ : Env) :
    ∃ τ, Run B emitHalfEntry σ τ
        (2 * (FairDivision.FE.rationalEntryBits (1 / 2)).length + 1) ∧
      τ.out = σ.out ++
        bitWords (FairDivision.FE.rationalEntryBits (1 / 2)) := by
  exact emitLiteralBits_run B hB _ σ

theorem emitOneEntry_run (B : ℕ) (hB : 1 < B) (σ : Env) :
    ∃ τ, Run B emitOneEntry σ τ
        (2 * (FairDivision.FE.rationalEntryBits 1).length + 1) ∧
      τ.out = σ.out ++
        bitWords (FairDivision.FE.rationalEntryBits 1) := by
  exact emitLiteralBits_run B hB _ σ

end LiteralBitEmitterRAM
end FairDivision.FE.Hardness
