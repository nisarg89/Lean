import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphAnswerCompositionRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerPolynomialBound

/-!
# Explicit polynomial allowance for the final FE answer RAM

The physical answer theorem already carries an exact instruction count.
Here the graph-table preparation allowance and the parser/vertex allowance
are bounded by one displayed polynomial in the public graph size, market
size, answer length, and binary rational height. At the release scale,
all expression-size coefficients are fixed constants.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketLocalCountExpr

/-- Graph and market-block table preparation takes at most a quadratic
number of instructions in the source graph size, with two fixed code-size
coefficients from the count expressions. -/
theorem graphMarketTablesAllowance_quadratic
    (s : ThresholdMarketScale) (n : ℕ) :
    s.graphMarketTablesAllowance (n := n) ≤
      1000 * (n + 1) * (n + 1) +
      (buyerCountExpr s).size * (n + 1) +
      (goodCountExpr s).size * (n + 1) := by
  have hb : 0 ≤ (buyerCountExpr s).size := Nat.zero_le _
  have hg : 0 ≤ (goodCountExpr s).size := Nat.zero_le _
  dsimp [graphMarketTablesAllowance]
  nlinarith

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- The exact allowance in the physical answer theorem is bounded by a
polynomial in all public dimensions and the binary rational height. -/
theorem graphToHZAnswerRAM_allowance_polynomial
    (bits : List Bool) :
    s.graphMarketTablesAllowance (n := n) +
      s.hzAnswerInstructionAllowance G bits ≤
    (1000 * (n + 1) * (n + 1) +
      (buyerCountExpr s).size * (n + 1) +
      (goodCountExpr s).size * (n + 1)) +
    (500 * (bits.length + 1) +
      500 * (s.marketSize G * s.marketSize G +
        s.marketSize G + 1) +
      5000 * (n + 1) *
        (Nat.size (s.hzAnswerMachineHeight bits) + 1)) := by
  exact Nat.add_le_add
    (s.graphMarketTablesAllowance_quadratic n)
    (s.hzAnswerInstructionAllowance_polynomial G bits)

/-- The finite RAM word bound itself has polynomial binary length.
This is the cost model's bit-width premise for the answer decoder. -/
theorem graphToHZAnswerRAM_wordWidth_polynomial
    (bits : List Bool) :
    Nat.size (s.hzGraphAnswerWordBound G bits) ≤
      Nat.size (s.hzAnswerWordBound G bits) +
      3 * Nat.size n +
      Nat.size (uniformCountBound s) + 20 := by
  exact s.hzGraphAnswerWordBound_size_le G bits

end ThresholdMarketScale
end FairDivision.FE.Hardness
