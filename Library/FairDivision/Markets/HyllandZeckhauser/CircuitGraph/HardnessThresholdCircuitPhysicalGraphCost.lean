import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitPhysicalGraphRAM
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitProducerWellFormed
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordSize
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Input-length bound for the physical circuit gadget producer

The dense graph has `(n + 4m)^2` cells. On the promised source
circuits, `n ≤ 2m`, while the canonical input carries at least one
tag bit for every gate. Thus both dimensions and all sparse edge
addresses are bounded by the input length.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitPhysicalGraphRAM

open CircuitHeaderRAM CircuitGateLoopRAM

/-- An explicit quadratic cost envelope for the fixed circuit-to-graph
program. The constant is deliberately loose so that later machine
translation can reuse the same bound. -/
def circuitGraphInputCost (L : ℕ) : ℕ :=
  1000 * (L + 1) ^ 2

/-- The raw wire count is at most twice the gate count on the promised
Pure-Circuit source language. -/
theorem canonical_circuit_wire_le_input
    {n m : ℕ} (C : PureCircuit n m)
    (hC : C.WellFormed) :
    n ≤ 2 * (pureCircuitBits C).length := by
  have hnm : n ≤ 2 * m :=
    C.raw_wire_count_le_twice_gates
      (C.producerWellFormed_of_wellFormed hC)
  have hm := gate_count_le_pureCircuitBits_length C
  omega

/-- The formula `n + 4m` and the at-most-seven-edge gate lists are
uniformly bounded by the canonical input length. -/
theorem canonical_circuit_graph_dimensions
    {n m : ℕ} (C : PureCircuit n m)
    (hC : C.WellFormed) :
    n + m * 4 ≤ 6 * (pureCircuitBits C).length ∧
    (thresholdCircuitEdgeIndexList C).length ≤
      7 * (pureCircuitBits C).length := by
  have hn := canonical_circuit_wire_le_input C hC
  have hm := gate_count_le_pureCircuitBits_length C
  have hidx := thresholdCircuitEdgeIndexList_length_le C
  omega

/-- The physical cost bound requires only the early size guard and the
seven-edge-per-gate count. This applies to every successfully parsed
word, even if the source promise is false. -/
theorem pureCircuitGraphCost_le_of_guard
    (n m E L : ℕ)
    (hnm : n ≤ 2 * m)
    (hm : m ≤ L)
    (hidx : E ≤ 7 * m) :
    pureCircuitGraphCost n m E ≤
      circuitGraphInputCost L := by
  let N := n + m * 4
  have hn : n ≤ 2 * L := by omega
  have hN : N ≤ 6 * L := by omega
  have hE : E ≤ 7 * L := by omega
  have hsn : Nat.size n ≤ n :=
    Lax109476Proofs.RationalSizeBounds.size_le_self n
  have hsm : Nat.size m ≤ m :=
    Lax109476Proofs.RationalSizeBounds.size_le_self m
  have hsN : Nat.size N ≤ N :=
    Lax109476Proofs.RationalSizeBounds.size_le_self N
  have hsnm : Nat.size n * m ≤ (2 * L) * L := by
    calc
      Nat.size n * m ≤ n * m :=
        Nat.mul_le_mul_right m hsn
      _ ≤ (2 * L) * L :=
        Nat.mul_le_mul hn hm
  have hNN : N * N ≤ (6 * L) * (6 * L) :=
    Nat.mul_le_mul hN hN
  have hcost :
      pureCircuitGraphCost n m E =
        34 * Nat.size n + 34 * Nat.size m +
        102 * Nat.size n * m + 379 * m +
        14 * E + 40 * Nat.size N +
        11 * (N * N) + 154 := by
    simp [pureCircuitGraphCost, naturalHeaderCost,
      gatePassBudget, N]
    ring
  rw [hcost]
  change 34 * Nat.size n + 34 * Nat.size m +
      102 * Nat.size n * m + 379 * m +
      14 * E + 40 * Nat.size N +
      11 * (N * N) + 154 ≤
        1000 * (L + 1) ^ 2
  nlinarith

/-- The exact instruction count of the fixed physical producer is
quadratic in the source word length on promised circuits. -/
theorem pureCircuitGraphCost_le_inputCost
    {n m : ℕ} (C : PureCircuit n m)
    (hC : C.WellFormed) :
    pureCircuitGraphCost n m
      (thresholdCircuitEdgeIndexList C).length ≤
        circuitGraphInputCost
          (pureCircuitBits C).length := by
  apply pureCircuitGraphCost_le_of_guard n m
    (thresholdCircuitEdgeIndexList C).length
    (pureCircuitBits C).length
  · exact C.raw_wire_count_le_twice_gates
      (C.producerWellFormed_of_wellFormed hC)
  · exact gate_count_le_pureCircuitBits_length C
  · exact thresholdCircuitEdgeIndexList_length_le C

end CircuitPhysicalGraphRAM
end FairDivision.FE.Hardness
