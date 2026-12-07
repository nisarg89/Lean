import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryGateNumeric
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Mathlib.Tactic

/-!
# Numeric triples for every unary-threshold gate

The physical writer branches on three integer comparisons and the
local AND/OR slot. It then writes one of the seven public Boolean
kind codes and two numeric operands. These formulas are exactly the
finite gate table used in the paper's unary decoder.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdNumericFields

open StrongSpernerUnaryGateNumeric
open StrongSpernerRawGateArraysRAM

/-- The threshold-cell triple in `(kind, first, second)` order. -/
def thresholdCellTriple
    (M k r slot : ℕ) : ℕ × ℕ × ℕ :=
  if k = 0 then
    (if r = 0 then 2 else 1, 0, 0)
  else if r = 0 then (2, 0, 0)
  else if k < r then (1, 0, 0)
  else if slot = 0 then
    (4,
      M + 2 * ((M + 1) * (k - 1) + (r - 1)) + 1,
      k - 1)
  else
    (5,
      M + 2 * ((M + 1) * (k - 1) + r) + 1,
      M + 2 * ((M + 1) * k + r))

/-- Each input gate has the canonical input triple. -/
theorem unaryThresholdInput_triple
    {M : ℕ} (j : Fin M) :
    (boolKind ((unaryThresholdCircuit M).gate
      (unaryThresholdInputGate j)),
     boolFirstOperand ((unaryThresholdCircuit M).gate
      (unaryThresholdInputGate j)),
     boolSecondOperand ((unaryThresholdCircuit M).gate
      (unaryThresholdInputGate j))) =
      (0, j.val, 0) := by
  simp [unaryThresholdCircuit,
    unaryThresholdInputGate,
    boolKind, boolFirstOperand,
    boolSecondOperand]

private theorem cellGate_lookup {M : ℕ}
    (k r : Fin (M + 1)) (slot : Fin 2) :
    (unaryThresholdCircuit M).gate (unaryThresholdCellGate k r slot) =
      (if hk : k.val = 0 then .constant (decide (r.val = 0))
      else if hr : r.val = 0 then .constant true
      else if hlarge : k.val < r.val then .constant false
      else if hs : slot.val = 0 then
        .conj
          (unaryThresholdBitGate
            (⟨k.val - 1, by omega⟩ : Fin (M + 1))
            (⟨r.val - 1, by omega⟩ : Fin (M + 1)))
          (unaryThresholdInputGate (⟨k.val - 1, by omega⟩ : Fin M))
      else .disj
        (unaryThresholdBitGate (⟨k.val - 1, by omega⟩ : Fin (M + 1)) r)
        (unaryThresholdCellGate k r 0)) := by
  simp only [unaryThresholdCircuit, unaryThresholdCellGate, Equiv.symm_apply_apply]

/-- The five branch cases are exhaustive: zero row, zero threshold,
above-diagonal cell, AND slot, and OR slot. -/
theorem unaryThresholdCell_triple
    {M : ℕ}
    (k r : Fin (M + 1)) (slot : Fin 2) :
    (boolKind ((unaryThresholdCircuit M).gate
      (unaryThresholdCellGate k r slot)),
     boolFirstOperand ((unaryThresholdCircuit M).gate
      (unaryThresholdCellGate k r slot)),
     boolSecondOperand ((unaryThresholdCircuit M).gate
      (unaryThresholdCellGate k r slot))) =
      thresholdCellTriple M k.val r.val slot.val := by
  simp only [cellGate_lookup]
  by_cases hk : k.val = 0
  · by_cases hr : r.val = 0
    · simp [Fin.ext_iff, unaryThresholdBitGate,
        thresholdCellTriple, hk, hr,
        boolKind, boolFirstOperand,
        boolSecondOperand]
    · simp [Fin.ext_iff, unaryThresholdBitGate,
        thresholdCellTriple, hk, hr,
        boolKind, boolFirstOperand,
        boolSecondOperand]
  · by_cases hr : r.val = 0
    · simp [Fin.ext_iff, unaryThresholdBitGate,
        thresholdCellTriple, hk, hr,
        boolKind, boolFirstOperand,
        boolSecondOperand]
    · by_cases hlarge : k.val < r.val
      · simp [Fin.ext_iff, unaryThresholdBitGate,
          thresholdCellTriple, hk, hr,
          hlarge, boolKind,
          boolFirstOperand,
          boolSecondOperand]
      · by_cases hs : slot.val = 0
        · simp [Fin.ext_iff, unaryThresholdBitGate,
            thresholdCellTriple, hk, hr,
            hlarge, hs,
            boolKind, boolFirstOperand,
            boolSecondOperand,
            unaryThresholdCellGate_numeric,
            unaryThresholdInputGate_numeric]
        · simp [Fin.ext_iff, unaryThresholdBitGate,
            thresholdCellTriple, hk, hr,
            hlarge, hs,
            boolKind, boolFirstOperand,
            boolSecondOperand,
            unaryThresholdCellGate_numeric]

/-- Every field in a threshold cell fits below the represented gate
and input capacities. -/
theorem thresholdCellTriple_bounded
    (M k r slot B : ℕ)
    (hk : k ≤ M) (hr : r ≤ M)
    (hs : slot < 2)
    (hinputB : M < B)
    (hgateB : unaryDecoderThresholdGates M < B) :
    (thresholdCellTriple M k r slot).1 < B ∧
    (thresholdCellTriple M k r slot).2.1 < B ∧
    (thresholdCellTriple M k r slot).2.2 < B := by
  have hTwo : 2 < B := by
    dsimp [unaryDecoderThresholdGates] at hgateB
    nlinarith
  have hKinds : 1 ≤ M → 5 < B := by
    intro hM
    dsimp [unaryDecoderThresholdGates] at hgateB
    nlinarith
  have hCurrentRow := Nat.mul_le_mul_left (M + 1) hk
  have hPreviousRow := Nat.mul_le_mul_left (M + 1)
    ((Nat.sub_le k 1).trans hk)
  have hCurrentIndex : (M + 1) * k + r + 1 ≤ (M + 1) * (M + 1) := by
    nlinarith
  have hPreviousIndex : (M + 1) * (k - 1) + r + 1 ≤
      (M + 1) * (M + 1) := by
    nlinarith
  have hCurrent : M + 2 * ((M + 1) * k + r) < B := by
    dsimp [unaryDecoderThresholdGates] at hgateB
    omega
  have hPrevious : M + 2 * ((M + 1) * (k - 1) + r) + 1 < B := by
    dsimp [unaryDecoderThresholdGates] at hgateB
    omega
  have hPreviousSub : M + 2 * ((M + 1) * (k - 1) + (r - 1)) + 1 < B := by
    have hSub := Nat.sub_le r 1
    omega
  unfold thresholdCellTriple
  split_ifs <;> dsimp <;> try omega
  all_goals
    have hM : 1 ≤ M := by omega
    have hFive := hKinds hM
    omega

end StrongSpernerUnaryThresholdNumericFields
end FairDivision.FE.Hardness
