import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitWordReduction
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitProducerWellFormed
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordSize
import Mathlib.Data.Nat.Size

/-!
# Output length of the dense circuit-to-threshold graph word

The four-slot gadget has `n+4m` vertices. On restricted source circuits,
producer well-formedness gives `n≤2m`, and the source word has at least `m`
bits. Thus the concrete dense edge matrix has a quadratic output-bit bound.
This is an output-size statement; machine running time is separate.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Each circuit word's gate table contributes at least one bit per gate. -/
theorem restrictedCircuit_gateCount_le_wordLength
    {n m : ℕ} (C : PureCircuit n m) :
    m ≤ (pureCircuitBits C).length :=
  gate_count_le_pureCircuitBits_length C

/-- On a restricted source circuit, the four-slot gadget dimension is at
most six times the length of the canonical source word. -/
theorem thresholdGadgetVertexCount_le_six_wordLength
    {n m : ℕ} (C : PureCircuit n m) (hC : C.WellFormed) :
    n + m * 4 ≤ 6 * (pureCircuitBits C).length := by
  have hproducer := C.producerWellFormed_of_wellFormed hC
  have hn : n ≤ 2 * m := C.raw_wire_count_le_twice_gates hproducer
  have hm : m ≤ (pureCircuitBits C).length :=
    restrictedCircuit_gateCount_le_wordLength C
  omega

/-- Concrete quadratic bit bound on the canonical threshold graph output. -/
theorem pureCircuitToThresholdWord_length_le_quadratic
    {n m : ℕ} (C : PureCircuit n m) (hC : C.WellFormed) :
    (pureCircuitToThresholdWord (pureCircuitBits C)).length ≤
      12 * (pureCircuitBits C).length + 1 +
        (6 * (pureCircuitBits C).length) *
          (6 * (pureCircuitBits C).length) := by
  let L := (pureCircuitBits C).length
  let v := n + m * 4
  have hv : v ≤ 6 * L :=
    thresholdGadgetVertexCount_le_six_wordLength C hC
  have hs : Nat.size v ≤ v :=
    Nat.size_le.2 v.lt_two_pow_self
  have hv2 : v * v ≤ (6 * L) * (6 * L) :=
    Nat.mul_le_mul hv hv
  rw [pureCircuitToThresholdWord_on_canonical C hC,
    thresholdGraphBits_length]
  change 2*v.size+1+v*v ≤ 12*L+1+(6*L)*(6*L)
  omega

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- The guarded circuit-to-threshold map has a quadratic output-length
bound on every Boolean word, including malformed and unpromised words. -/
theorem pureCircuitToThresholdWord_length_le_quadratic_total
    (circuitWord : List Bool) :
    (pureCircuitToThresholdWord circuitWord).length ≤
      12 * circuitWord.length + 1 +
        (6 * circuitWord.length) *
          (6 * circuitWord.length) := by
  cases hdecode : decodePureCircuitWord circuitWord with
  | none =>
      simp [pureCircuitToThresholdWord, hdecode]
  | some packed =>
      rcases packed with ⟨n, m, C⟩
      by_cases hguard : n ≤ 2 * m ∧ m ≤ circuitWord.length
      · have hv : n + m * 4 ≤ 6 * circuitWord.length := by
          omega
        have hs : Nat.size (n + m * 4) ≤ n + m * 4 :=
          Nat.size_le.2 (n + m * 4).lt_two_pow_self
        have hv2 : (n + m * 4) * (n + m * 4) ≤
            (6 * circuitWord.length) *
              (6 * circuitWord.length) :=
          Nat.mul_le_mul hv hv
        simp [pureCircuitToThresholdWord, hdecode, hguard, thresholdGraphBits_length]
        omega
      · simp [pureCircuitToThresholdWord, hdecode, hguard]

end FairDivision.FE.Hardness
