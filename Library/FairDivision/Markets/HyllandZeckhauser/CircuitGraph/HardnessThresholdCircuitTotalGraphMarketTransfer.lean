import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalGraphRAMExecution
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketWordDefaultBranches
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitOffsetHZWordReduction

/-!
# Semantic relay from the numeric graph machine to the Boolean market map

The fixed graph machine writes numeric zero/one words; the released
market map reads Boolean words. These two alphabets are kept separate.
On rejected source parses the numeric output is empty, and on promised
canonical circuits its decoded Boolean graph word is the canonical
threshold graph.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitTotalGraphMarketHandoff

open CircuitTotalGraphRAMExecution

variable (s : ThresholdMarketScale)

theorem rejected_source_market_default
    (bits : List Bool)
    (hbad : decodePureCircuitWord bits = none) :
    totalGraphOutputWords bits = [] ∧
      thresholdGraphWordToOffsetHZMarketWord s [] = [] := by
  exact ⟨totalGraphOutputWords_invalid
    bits hbad, marketWord_empty s⟩

theorem promised_source_market_exact
    {n m : ℕ} (C : PureCircuit n m)
    (hC : C.WellFormed)
    (hpositive : 0 < n + m * 4) :
    thresholdGraphWordToOffsetHZMarketWord s
      (thresholdGraphBits
        (thresholdGraphOfPureCircuit C)) =
      pureCircuitWordToOffsetHZMarketWord s
        (pureCircuitBits C) := by
  unfold pureCircuitWordToOffsetHZMarketWord
  rw [pureCircuitToThresholdWord_on_canonical C hC]

end CircuitTotalGraphMarketHandoff
end FairDivision.FE.Hardness
