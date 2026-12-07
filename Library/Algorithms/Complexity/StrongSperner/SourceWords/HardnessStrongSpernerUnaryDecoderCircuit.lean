import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryExactThreshold
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitPrefixExtension
import Mathlib.Data.BitVec
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

/-!
# Finite polynomial circuit from unary digits to binary coordinate bits

The prefix threshold table is followed by two gates per possible exact
count and a running OR chain for each binary output bit. An exact-count
gate is true only at the attained one-count; the OR chain selects the
binary fields of `max 1 count - 1`, including the all-zero convention.
There are `M + 2(M+1)^2 + 2(M+1) + (Nat.size M)(M+1)` gates.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Count of gates in the threshold prefix. -/
def unaryDecoderThresholdGates (M : ℕ) : ℕ :=
  M + ((M + 1) * (M + 1)) * 2

/-- Count of gates in the exact-count block. -/
def unaryDecoderExactGates (M : ℕ) : ℕ :=
  (M + 1) * 2

/-- Total count of gates in the coordinate decoder. -/
def unaryDecoderGates (M : ℕ) : ℕ :=
  (unaryDecoderThresholdGates M + unaryDecoderExactGates M) +
    Nat.size M * (M + 1)

/-- A count in `[0,M]` denotes the manuscript's grid coordinate
`max 1 count - 1`. -/
def unaryDecoderCountCoord {M : ℕ} (hM : 2 ≤ M)
    (count : Fin (M + 1)) : Fin M :=
  ⟨max 1 count.val - 1, by
    have hcount : count.val ≤ M := by omega
    have hmax : max 1 count.val ≤ M :=
      max_le (by omega) hcount
    omega⟩

/-- Bit `bit` of the coordinate denoted by an exact count. -/
def unaryDecoderCountBit {M : ℕ} (hM : 2 ≤ M)
    (count : Fin (M + 1))
    (bit : Fin (Nat.size M)) : Bool :=
  (BitVec.ofNatLT (unaryDecoderCountCoord hM count).val
    (Nat.lt_trans (unaryDecoderCountCoord hM count).isLt
      (Nat.lt_size_self M))).getLsb bit

/-- Three tagged regions: the threshold prefix, exact-count gates,
and per-output-bit OR chains. -/
def unaryDecoderGateCode (M : ℕ) :
    ((Fin (unaryDecoderThresholdGates M) ⊕
        (Fin (M + 1) × Fin 2)) ⊕
      (Fin (Nat.size M) × Fin (M + 1))) ≃
      Fin (unaryDecoderGates M) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr
      (Equiv.refl (Fin (unaryDecoderThresholdGates M)))
      finProdFinEquiv).trans finSumFinEquiv)
    finProdFinEquiv).trans finSumFinEquiv

/-- Embed a threshold-prefix gate in the decoder. -/
def unaryDecoderThresholdGate {M : ℕ}
    (gate : Fin (unaryDecoderThresholdGates M)) :
    Fin (unaryDecoderGates M) :=
  unaryDecoderGateCode M (.inl (.inl gate))

/-- Gate `0` negates the next threshold; gate `1` conjoins it
with the current threshold. The last count uses a true constant as
its gate `0`, since the next threshold is outside the table. -/
def unaryDecoderExactGate {M : ℕ}
    (count : Fin (M + 1)) (slot : Fin 2) :
    Fin (unaryDecoderGates M) :=
  unaryDecoderGateCode M (.inl (.inr (count, slot)))

/-- One gate in the running OR chain for output bit `bit`. -/
def unaryDecoderOutputGate {M : ℕ}
    (bit : Fin (Nat.size M)) (count : Fin (M + 1)) :
    Fin (unaryDecoderGates M) :=
  unaryDecoderGateCode M (.inr (bit, count))

/-- Actual Boolean gate array implementing the coordinate decoder. -/
def unaryDecoderCircuit (M : ℕ) (hM : 2 ≤ M) :
    FairDivision.FE.BoolCircuit M (Nat.size M)
      (unaryDecoderGates M) where
  gate g :=
    match (unaryDecoderGateCode M).symm g with
    | .inl (.inl t) =>
        ((unaryThresholdCircuit M).gate t).mapRefs
          unaryDecoderThresholdGate
    | .inl (.inr (count, slot)) =>
        if hslot : slot.val = 0 then
          if hlast : count.val = M then
            .constant true
          else
            .negate (unaryDecoderThresholdGate
              (unaryThresholdBitGate
                (⟨M, by omega⟩ : Fin (M + 1))
                (⟨count.val + 1, by omega⟩ : Fin (M + 1))))
        else
          .conj
            (unaryDecoderThresholdGate
              (unaryThresholdBitGate
                (⟨M, by omega⟩ : Fin (M + 1)) count))
            (unaryDecoderExactGate count 0)
    | .inr (bit, count) =>
        if hzero : count.val = 0 then
          if unaryDecoderCountBit hM count bit then
            .disj (unaryDecoderExactGate count 1)
              (unaryDecoderExactGate count 1)
          else .constant false
        else if unaryDecoderCountBit hM count bit then
          .disj
            (unaryDecoderOutputGate bit
              (⟨count.val - 1, by omega⟩ : Fin (M + 1)))
            (unaryDecoderExactGate count 1)
        else
          .disj
            (unaryDecoderOutputGate bit
              (⟨count.val - 1, by omega⟩ : Fin (M + 1)))
            (unaryDecoderOutputGate bit
              (⟨count.val - 1, by omega⟩ : Fin (M + 1)))
  output bit := unaryDecoderOutputGate bit
    (⟨M, by omega⟩ : Fin (M + 1))

/-- The decoder's gate count has the stated low-degree formula. -/
theorem unaryDecoderGates_formula (M : ℕ) :
    unaryDecoderGates M =
      M + 2 * (M + 1) * (M + 1) +
        2 * (M + 1) + Nat.size M * (M + 1) := by
  unfold unaryDecoderGates unaryDecoderThresholdGates
    unaryDecoderExactGates
  ring

end FairDivision.FE.Hardness
