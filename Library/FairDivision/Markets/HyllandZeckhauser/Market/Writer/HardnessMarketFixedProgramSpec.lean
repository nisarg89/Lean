import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFixedProgram
import Mathlib.Tactic

/-!
# Fixed-program contract on every admissible source graph

The command is chosen once from the singleton graph; the contract is
then instantiated with any admissible graph and its canonical public
bit word.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

theorem marketReductionProgram_spec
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
      s.marketReductionProgram
      (fun σ τ =>
        τ.inp = tail ∧
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      (((9 * (Nat.size n + 1) + 8) +
        (25 * Nat.size n + 22) + 2 + 4) +
        s.readGraphEmitCost G) := by
  rw [s.marketReductionProgram_eq G hG]
  exact s.readBitGraphAndEmitMarket_spec G hG B hbinaryB hGraphB hB6 hUniform
    hmarketB hmarketSquareB hwireTwo tail

end ThresholdMarketScale
end FairDivision.FE.Hardness
