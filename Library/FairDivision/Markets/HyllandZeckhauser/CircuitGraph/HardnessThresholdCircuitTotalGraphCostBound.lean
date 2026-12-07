import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCompleteGraphRAM
import Mathlib.Tactic

/-!
# Uniform physical cost bound for decoded source circuits

Both public dimensions are bounded by the source-length guard. The
complete gate-table loop, sparse marker, and dense graph writer
therefore fit one quadratic bound in the Boolean source length.
Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitTotalGraphCostBound

/-- The cost expression of the complete table-to-graph command. -/
def completeGraphCost
    (n m L : ℕ) : ℕ :=
  (((3000 * (L + 1) + 4104) * m + 6) +
    14 * (7 * m) +
    2 + 1000 *
      ((n + m * 4) * (n + m * 4) +
        Nat.size (n + m * 4) + 1) +
    300)

/-- A shorter gate-table suffix and capped dimension fields give a
single quadratic cost allowance for the physical graph producer. -/
theorem completeGraphCost_quadratic
    (n m L T : ℕ)
    (hn : n < 16 * (L + 1))
    (hm : m < 16 * (L + 1))
    (hT : T ≤ L) :
    completeGraphCost n m T ≤
      10000000 * (L + 1) ^ 2 := by
  let X := L + 1
  let N := n + m * 4
  have hX : 1 ≤ X := by omega
  have hsource : T + 1 ≤ X := by
    dsimp [X]
    omega
  have hmX : m ≤ 16 * X := by
    omega
  have hN : N ≤ 80 * X := by
    dsimp [N]
    omega
  have hNsize : Nat.size N ≤ N :=
    Lax109476Proofs.RationalSizeBounds.size_le_self N
  have hfactor :
      3000 * (T + 1) + 4104 ≤
        7104 * X := by
    omega
  have hloop :=
    Nat.mul_le_mul hfactor hmX
  have hsquare := Nat.mul_le_mul hN hN
  have hXsq : X ≤ X ^ 2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left X hX
  have hXsqPos : 1 ≤ X ^ 2 := hX.trans hXsq
  change (3000 * (T + 1) + 4104) * m + 6 + 14 * (7 * m) + 2 +
      1000 * (N * N + Nat.size N + 1) + 300 ≤ 10000000 * X ^ 2
  nlinarith [hN, hNsize, hmX, hloop, hsquare, hXsq, hXsqPos]

end CircuitTotalGraphCostBound
end FairDivision.FE.Hardness
