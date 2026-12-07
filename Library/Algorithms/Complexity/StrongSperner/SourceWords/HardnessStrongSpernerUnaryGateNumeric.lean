import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdCircuit
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderCircuit
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedUnaryCircuit
import Mathlib.Tactic

/-!
# Numeric gate addresses in the unary decoder and boundary correction

These formulas eliminate finite equivalence decoding from the physical
writer. A threshold cell is row-major with two slots; the exact-count
block has two slots per count; each output bit has `M+1` OR gates;
and the four boundary gates follow the complete raw prefix.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryGateNumeric

/-- Input bits are the first gates of the threshold table. -/
theorem unaryThresholdInputGate_numeric
    {M : ℕ} (j : Fin M) :
    (unaryThresholdInputGate j).val = j.val := by
  simp [unaryThresholdInputGate,
    unaryThresholdGateCode,
    finSumFinEquiv_apply_left]

/-- Row-major threshold-cell address. -/
theorem unaryThresholdCellGate_numeric
    {M : ℕ} (k r : Fin (M + 1))
    (slot : Fin 2) :
    (unaryThresholdCellGate k r slot).val =
      M + 2 * ((M + 1) * k.val + r.val) +
        slot.val := by
  simp [unaryThresholdCellGate,
    unaryThresholdGateCode,
    unaryThresholdCellCode,
    finSumFinEquiv_apply_right,
    Fin.val_natAdd,
    Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm, Nat.mul_comm]

/-- The threshold prefix is unchanged at the front of the full
coordinate decoder. -/
theorem unaryDecoderThresholdGate_numeric
    {M : ℕ}
    (g : Fin (unaryDecoderThresholdGates M)) :
    (unaryDecoderThresholdGate g).val = g.val := by
  rfl

/-- Exact-count gate `slot` of `count` follows the threshold table. -/
theorem unaryDecoderExactGate_numeric
    {M : ℕ} (count : Fin (M + 1))
    (slot : Fin 2) :
    (unaryDecoderExactGate count slot).val =
      unaryDecoderThresholdGates M +
        2 * count.val + slot.val := by
  change unaryDecoderThresholdGates M + (slot.val + 2 * count.val) = _
  omega

/-- OR-chain gate `count` of binary output `bit` follows all exact
count gates. -/
theorem unaryDecoderOutputGate_numeric
    {M : ℕ} (bit : Fin (Nat.size M))
    (count : Fin (M + 1)) :
    (unaryDecoderOutputGate bit count).val =
      unaryDecoderThresholdGates M +
        2 * (M + 1) +
        (M + 1) * bit.val + count.val := by
  change (unaryDecoderThresholdGates M + (M + 1) * 2) +
    (count.val + (M + 1) * bit.val) = _
  omega

/-- Old raw-unary gates retain their numeric addresses in the
corrected label circuit. -/
theorem unaryCorrectedOldGate_numeric
    {N rawGates : ℕ}
    (g : Fin rawGates) :
    (unaryCorrectedOldGate (N := N) g).val =
      g.val := by
  simp [unaryCorrectedOldGate,
    unaryCorrectedGateCode,
    finSumFinEquiv_apply_left]

/-- Four boundary gates per coordinate follow the raw prefix. -/
theorem unaryCorrectedBlockGate_numeric
    {N rawGates : ℕ}
    (i : Fin N) (slot : Fin 4) :
    (unaryCorrectedBlockGate
      (rawGates := rawGates) i slot).val =
      rawGates + 4 * i.val + slot.val := by
  simp [unaryCorrectedBlockGate,
    unaryCorrectedGateCode,
    finSumFinEquiv_apply_right,
    Fin.val_natAdd,
    Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm, Nat.mul_comm]

/-- A coordinate copy of a decoder gate uses one contiguous block
of `unaryDecoderGates M` addresses. -/
theorem parallelUnaryDecoderGate_numeric
    {N M : ℕ}
    (i : Fin N)
    (g : Fin (unaryDecoderGates M)) :
    (finProdFinEquiv (i, g)).val =
      unaryDecoderGates M * i.val + g.val := by
  simp [finProdFinEquiv,
    Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm, Nat.mul_comm]

end StrongSpernerUnaryGateNumeric
end FairDivision.FE.Hardness
