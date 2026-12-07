import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryGateNumeric
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Mathlib.Tactic

/-!
# Numeric triples for the exact-count and output-bit decoder regions

The three regions of the coordinate decoder can be emitted with
contiguous counted loops. These formulas specify the exact
`(kind, first, second)` record of the latter two regions, including
the all-zero convention for the first OR-chain cell.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryExactOutputNumericFields

open StrongSpernerRawGateArraysRAM
open StrongSpernerUnaryGateNumeric

/-- Two slots for each exact unary count. -/
def exactCountTriple (M count slot : ℕ) :
    ℕ × ℕ × ℕ :=
  if slot = 0 then
    if count = M then (2, 0, 0)
    else
      (3,
        M + 2 * ((M + 1) * M + (count + 1)) + 1,
        0)
  else
    (4,
      M + 2 * ((M + 1) * M + count) + 1,
      unaryDecoderThresholdGates M +
        2 * count)

/-- OR-chain cell for one coordinate bit and one exact count. -/
def outputBitTriple
    (M bit count : ℕ) (set : Bool) :
    ℕ × ℕ × ℕ :=
  let exact := unaryDecoderThresholdGates M +
    2 * count + 1
  let previous := unaryDecoderThresholdGates M +
    2 * (M + 1) +
    (M + 1) * bit + (count - 1)
  if count = 0 then
    if set then (5, exact, exact)
    else (1, 0, 0)
  else if set then (5, previous, exact)
  else (5, previous, previous)

private theorem exactGate_lookup {M : ℕ} (hM : 2 ≤ M)
    (count : Fin (M + 1)) (slot : Fin 2) :
    (unaryDecoderCircuit M hM).gate (unaryDecoderExactGate count slot) =
      (if hslot : slot.val = 0 then
        if hlast : count.val = M then .constant true
        else .negate (unaryDecoderThresholdGate
          (unaryThresholdBitGate (⟨M, by omega⟩ : Fin (M + 1))
            (⟨count.val + 1, by omega⟩ : Fin (M + 1))))
      else .conj (unaryDecoderThresholdGate
        (unaryThresholdBitGate (⟨M, by omega⟩ : Fin (M + 1)) count))
        (unaryDecoderExactGate count 0)) := by
  simp only [unaryDecoderCircuit, unaryDecoderExactGate,
    Equiv.symm_apply_apply]

private theorem outputGate_lookup {M : ℕ} (hM : 2 ≤ M)
    (bit : Fin (Nat.size M)) (count : Fin (M + 1)) :
    (unaryDecoderCircuit M hM).gate (unaryDecoderOutputGate bit count) =
      (if hzero : count.val = 0 then
        if unaryDecoderCountBit hM count bit then
          .disj (unaryDecoderExactGate count 1) (unaryDecoderExactGate count 1)
        else .constant false
      else if unaryDecoderCountBit hM count bit then
        .disj (unaryDecoderOutputGate bit
          (⟨count.val - 1, by omega⟩ : Fin (M + 1)))
          (unaryDecoderExactGate count 1)
      else .disj (unaryDecoderOutputGate bit
        (⟨count.val - 1, by omega⟩ : Fin (M + 1)))
        (unaryDecoderOutputGate bit (⟨count.val - 1, by omega⟩ : Fin (M + 1)))) := by
  simp only [unaryDecoderCircuit, unaryDecoderOutputGate,
    Equiv.symm_apply_apply]

theorem unaryDecoderExactGate_triple
    {M : ℕ} (hM : 2 ≤ M)
    (count : Fin (M + 1)) (slot : Fin 2) :
    let Q := unaryDecoderCircuit M hM
    (boolKind (Q.gate (unaryDecoderExactGate count slot)),
     boolFirstOperand
       (Q.gate (unaryDecoderExactGate count slot)),
     boolSecondOperand
       (Q.gate (unaryDecoderExactGate count slot))) =
      exactCountTriple M count.val slot.val := by
  dsimp only
  simp only [exactGate_lookup]
  by_cases hs : slot.val = 0
  · by_cases hlast : count.val = M
    · simp [Fin.ext_iff, unaryThresholdBitGate,
        exactCountTriple, hs, hlast,
        boolKind, boolFirstOperand,
        boolSecondOperand]
    · simp [Fin.ext_iff, unaryThresholdBitGate,
        exactCountTriple, hs, hlast,
        boolKind, boolFirstOperand,
        boolSecondOperand,
        unaryDecoderThresholdGate_numeric,
        unaryThresholdCellGate_numeric]
      erw [unaryDecoderThresholdGate_numeric, unaryThresholdCellGate_numeric]
      rfl
  · simp [Fin.ext_iff, unaryThresholdBitGate,
      exactCountTriple, hs,
      boolKind, boolFirstOperand,
      boolSecondOperand,
      unaryDecoderThresholdGate_numeric,
      unaryThresholdCellGate_numeric,
      unaryDecoderExactGate_numeric]
    erw [unaryDecoderThresholdGate_numeric, unaryThresholdCellGate_numeric]
    rfl

theorem unaryDecoderOutputGate_triple
    {M : ℕ} (hM : 2 ≤ M)
    (bit : Fin (Nat.size M))
    (count : Fin (M + 1)) :
    let Q := unaryDecoderCircuit M hM
    (boolKind (Q.gate
      (unaryDecoderOutputGate bit count)),
     boolFirstOperand (Q.gate
       (unaryDecoderOutputGate bit count)),
     boolSecondOperand (Q.gate
       (unaryDecoderOutputGate bit count))) =
      outputBitTriple M bit.val count.val
        (unaryDecoderCountBit hM count bit) := by
  dsimp only
  simp only [outputGate_lookup]
  by_cases hzero : count.val = 0
  · by_cases hset : unaryDecoderCountBit hM
        count bit = true
    · simp [Fin.ext_iff, unaryDecoderExactGates, Nat.mul_comm,
        outputBitTriple, hzero, hset,
        boolKind, boolFirstOperand,
        boolSecondOperand,
        unaryDecoderExactGate_numeric]
    · have hfalse : unaryDecoderCountBit hM
          count bit = false := by
        cases h : unaryDecoderCountBit hM count bit <;>
          simp_all
      simp [Fin.ext_iff, unaryDecoderExactGates, Nat.mul_comm,
        outputBitTriple, hzero, hfalse,
        boolKind, boolFirstOperand,
        boolSecondOperand]
  · by_cases hset : unaryDecoderCountBit hM
        count bit = true
    · simp [Fin.ext_iff, unaryDecoderExactGates, Nat.mul_comm,
        outputBitTriple, hzero, hset,
        boolKind, boolFirstOperand,
        boolSecondOperand,
        unaryDecoderExactGate_numeric,
        unaryDecoderOutputGate_numeric]
    · have hfalse : unaryDecoderCountBit hM
          count bit = false := by
        cases h : unaryDecoderCountBit hM count bit <;>
          simp_all
      simp [Fin.ext_iff, unaryDecoderExactGates, Nat.mul_comm,
        outputBitTriple, hzero, hfalse,
        boolKind, boolFirstOperand,
        boolSecondOperand,
        unaryDecoderOutputGate_numeric]

end StrongSpernerUnaryExactOutputNumericFields
end FairDivision.FE.Hardness
