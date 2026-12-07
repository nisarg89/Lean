import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore
import Mathlib.Data.Nat.Size

/-!
# A binary-length budget for FE Boolean circuits

This counts a fixed gate tag plus the binary lengths of the referenced
addresses. The resulting bound is polynomial in the circuit's input, output,
and gate counts. A concrete injective serialization and a uniform circuit
constructor for the Sperner reduction remain separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Bit-cost model for one tagged gate. -/
def BoolGate.bitCost {inputs gates : ℕ} : BoolGate inputs gates → ℕ
  | .input j => 3 + Nat.size j.val
  | .constant _ => 3
  | .negate j => 3 + Nat.size j.val
  | .conj j k => 3 + Nat.size j.val + Nat.size k.val
  | .disj j k => 3 + Nat.size j.val + Nat.size k.val
  | .exclusiveOr j k => 3 + Nat.size j.val + Nat.size k.val

/-- A uniform per-gate budget using the input and gate arities. -/
def BoolCircuit.gateBitBudget (inputs gates : ℕ) : ℕ :=
  3 + Nat.size inputs + 2 * Nat.size gates

/-- Every gate fits the arity-based bit budget. -/
theorem BoolGate.bitCost_le_budget {inputs gates : ℕ}
    (g : BoolGate inputs gates) :
    g.bitCost ≤ BoolCircuit.gateBitBudget inputs gates := by
  cases g with
  | input j =>
      have h := Nat.size_le_size (Nat.le_of_lt j.isLt)
      simp only [BoolGate.bitCost, BoolCircuit.gateBitBudget]
      omega
  | constant b =>
      simp only [BoolGate.bitCost, BoolCircuit.gateBitBudget]
      omega
  | negate j =>
      have h := Nat.size_le_size (Nat.le_of_lt j.isLt)
      simp only [BoolGate.bitCost, BoolCircuit.gateBitBudget]
      omega
  | conj j k =>
      have hj := Nat.size_le_size (Nat.le_of_lt j.isLt)
      have hk := Nat.size_le_size (Nat.le_of_lt k.isLt)
      simp only [BoolGate.bitCost, BoolCircuit.gateBitBudget]
      omega
  | disj j k =>
      have hj := Nat.size_le_size (Nat.le_of_lt j.isLt)
      have hk := Nat.size_le_size (Nat.le_of_lt k.isLt)
      simp only [BoolGate.bitCost, BoolCircuit.gateBitBudget]
      omega
  | exclusiveOr j k =>
      have hj := Nat.size_le_size (Nat.le_of_lt j.isLt)
      have hk := Nat.size_le_size (Nat.le_of_lt k.isLt)
      simp only [BoolGate.bitCost, BoolCircuit.gateBitBudget]
      omega

/-- Total bit-cost model, including output-gate addresses. -/
def BoolCircuit.bitCost {inputs outputs gates : ℕ}
    (C : BoolCircuit inputs outputs gates) : ℕ :=
  (∑ i : Fin gates, (C.gate i).bitCost) +
    ∑ o : Fin outputs, Nat.size (C.output o).val

/-- The bit-cost model has an explicit polynomial bound. -/
theorem BoolCircuit.bitCost_le_budget {inputs outputs gates : ℕ}
    (C : BoolCircuit inputs outputs gates) :
    C.bitCost ≤ gates * BoolCircuit.gateBitBudget inputs gates +
      outputs * Nat.size gates := by
  have hg : (∑ i : Fin gates, (C.gate i).bitCost) ≤
      gates * BoolCircuit.gateBitBudget inputs gates := by
    calc
      (∑ i : Fin gates, (C.gate i).bitCost) ≤
          ∑ _i : Fin gates, BoolCircuit.gateBitBudget inputs gates := by
            apply Finset.sum_le_sum
            intro i hi
            exact (C.gate i).bitCost_le_budget
      _ = gates * BoolCircuit.gateBitBudget inputs gates := by simp
  have ho : (∑ o : Fin outputs, Nat.size (C.output o).val) ≤
      outputs * Nat.size gates := by
    calc
      (∑ o : Fin outputs, Nat.size (C.output o).val) ≤
          ∑ _o : Fin outputs, Nat.size gates := by
            apply Finset.sum_le_sum
            intro o ho
            exact Nat.size_le_size (Nat.le_of_lt (C.output o).isLt)
      _ = outputs * Nat.size gates := by simp
  dsimp [BoolCircuit.bitCost]
  omega

end FairDivision.FE
