import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordSearchReduction
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedSizeBudget
import Mathlib.Data.Nat.Size

/-!
# Bit length of the concrete Pure-Circuit word emitter

These theorems count bits emitted by the actual framed gate-table encoder.
They are output-size facts only. They do not bound time spent evaluating the
`Fin` gate table or constructing the tagged circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every wire address in an `n`-wire circuit fits this framed bit budget. -/
def pureWireIndexBitBudget (n : ℕ) : ℕ :=
  2 * Nat.size n + 1

/-- A gate has one two-bit kind tag and at most three framed addresses. -/
def pureGateBitBudget (n : ℕ) : ℕ :=
  2 + 3 * pureWireIndexBitBudget n

/-- The bounded wire index uses at most the declared-width budget. -/
theorem pureWireIndexBits_length_le {n : ℕ} (u : Fin n) :
    (pureWireIndexBits u).length ≤ pureWireIndexBitBudget n := by
  have hsize := Nat.size_le_size (Nat.le_of_lt u.isLt)
  simp only [pureWireIndexBits,
    FairDivision.FE.lengthPrefixedNatBits_length,
    pureWireIndexBitBudget]
  omega

/-- Exact gate tags and bounded addresses give a uniform record size. -/
theorem pureGateBits_length_le {n : ℕ} (g : PureGate n) :
    (pureGateBits g).length ≤ pureGateBitBudget n := by
  cases g with
  | neg u v =>
      have hu := pureWireIndexBits_length_le u
      have hv := pureWireIndexBits_length_le v
      simp only [pureGateBits, List.length_append,
        List.length_cons, List.length_nil, pureGateBitBudget]
      omega
  | nor u v w =>
      have hu := pureWireIndexBits_length_le u
      have hv := pureWireIndexBits_length_le v
      have hw := pureWireIndexBits_length_le w
      simp only [pureGateBits, List.length_append,
        List.length_cons, List.length_nil, pureGateBitBudget]
      omega
  | purify u v w =>
      have hu := pureWireIndexBits_length_le u
      have hv := pureWireIndexBits_length_le v
      have hw := pureWireIndexBits_length_le w
      simp only [pureGateBits, List.length_append,
        List.length_cons, List.length_nil, pureGateBitBudget]
      omega

/-- Every gate record has at least its two kind-tag bits. -/
theorem pureGateBits_two_le_length {n : ℕ} (g : PureGate n) :
    2 ≤ (pureGateBits g).length := by
  cases g <;> simp [pureGateBits]

/-- The emitted table has at most `G` times the per-gate budget. -/
theorem pureGateTableBits_length_le (n G : ℕ)
    (gate : Fin G → PureGate n) :
    (pureGateTableBits n G gate).length ≤
      G * pureGateBitBudget n := by
  induction G with
  | zero => simp [pureGateTableBits]
  | succ G ih =>
      have hhead := pureGateBits_length_le (gate 0)
      have htail := ih (Fin.tail gate)
      simp only [pureGateTableBits, List.length_append]
      calc
        (pureGateBits (gate 0)).length +
            (pureGateTableBits n G (Fin.tail gate)).length ≤
          pureGateBitBudget n + G * pureGateBitBudget n :=
            Nat.add_le_add hhead htail
        _ = (G + 1) * pureGateBitBudget n := by
          simp [Nat.add_mul, Nat.add_comm]

/-- Every raw gate contributes at least two bits to the input table. -/
theorem pureGateTableBits_gate_count_le_length (n G : ℕ)
    (gate : Fin G → PureGate n) :
    G ≤ (pureGateTableBits n G gate).length := by
  induction G with
  | zero => simp [pureGateTableBits]
  | succ G ih =>
      have hhead := pureGateBits_two_le_length (gate 0)
      have htail := ih (Fin.tail gate)
      simp only [pureGateTableBits, List.length_append]
      omega

/-- The concrete circuit word has an explicit bounded binary length. -/
theorem pureCircuitBits_length_le {n G : ℕ}
    (C : PureCircuit n G) :
    (pureCircuitBits C).length ≤
      pureWireIndexBitBudget n + pureWireIndexBitBudget G +
        G * pureGateBitBudget n := by
  have htable := pureGateTableBits_length_le n G C.gate
  simp only [pureCircuitBits, List.length_append,
    FairDivision.FE.lengthPrefixedNatBits_length,
    pureWireIndexBitBudget]
  omega

/-- A valid input word is at least as long as its raw gate count. -/
theorem gate_count_le_pureCircuitBits_length {n G : ℕ}
    (C : PureCircuit n G) :
    G ≤ (pureCircuitBits C).length := by
  have htable := pureGateTableBits_gate_count_le_length n G C.gate
  simp only [pureCircuitBits, List.length_append]
  omega

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The actual output of the staged fanout emitter obeys the framed
wire/gate word budget. -/
theorem pureFanoutWord_length_le :
    C.pureFanoutWord.length ≤
      pureWireIndexBitBudget C.fanoutClosedWireCount +
      pureWireIndexBitBudget C.fanoutClosedGateCount +
        C.fanoutClosedGateCount *
          pureGateBitBudget C.fanoutClosedWireCount := by
  exact pureCircuitBits_length_le C.closedCircuit

/-- Both emitted dimensions are linearly bounded by the raw gate count
under the source promise. This is an output-size ingredient only. -/
theorem pureFanoutWord_dimensions_le
    (hC : C.ProducerWellFormed) :
    C.fanoutClosedWireCount ≤ 8 * gates + 2 ∧
      C.fanoutClosedGateCount ≤ 5 * gates + 2 :=
  C.taggedCircuit_size_le_raw_gates hC

end PureCircuit
end FairDivision.FE.Hardness
