import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketBinaryGraphHeaderRAM
import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterCoreRAM
import ArithmeticPrograms.Rational.RationalTableBitstream

/-! The unchanged natural-header bit grammar shared by graph and rectangular rational readers. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.GraphBitHeaderRAM

open FairDivision.FE.Hardness.LiteralBitEmitterRAM

theorem bitWords_lengthPrefixedNatBits
    (n : ℕ) (tail : List ℕ) :
    bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++ tail =
      List.replicate (Nat.size n) 1 ++
        0 :: (bitWords (Computability.encodeNat n) ++ tail) := by
  simp [FairDivision.FE.lengthPrefixedNatBits,
    bitWords, bitWord, List.map_append,
    List.map_replicate, List.append_assoc]

end FairDivision.FE.Hardness.GraphBitHeaderRAM
