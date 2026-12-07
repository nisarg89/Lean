import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryRawAppendNumeric
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelNumericGateArrays
import Mathlib.Tactic

/-!
# Numeric map from binary source inputs to decoder output gates

The original circuit's input-gate translation can use one physical
array lookup.  This file fixes the exact coordinate-major order and
the value of every map cell.  A counted RAM initializer writes these
cells before the original-gate append.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerDecoderOutputMapNumeric

open StrongSpernerParallelNumericGateArrays
open StrongSpernerUnaryRawAppendNumeric
open StrongSpernerUnaryGateNumeric

/-- Address of one binary output of one coordinate decoder. -/
def decoderOutputAddress
    (M coordinate bit : ℕ) : ℕ :=
  unaryDecoderGates M * coordinate +
    unaryDecoderThresholdGates M +
    unaryDecoderExactGates M +
    (M + 1) * bit + M

/-- The map cells use the original circuit's flat binary input order. -/
def decoderOutputWords (N M : ℕ) : List ℕ :=
  List.ofFn fun j : Fin (N * Nat.size M) =>
    unaryParallelOutputAddress N M j

theorem decoderOutputAddress_typed
    {N M : ℕ} (hM : 2 ≤ M)
    (coordinate : Fin N)
    (bit : Fin (Nat.size M)) :
    decoderOutputAddress M coordinate.val bit.val =
      ((parallelUnaryDecoder N M hM).output
        (finProdFinEquiv (coordinate, bit))).val := by
  rw [← unaryParallelOutputAddress_eq N M hM]
  simp only [decoderOutputAddress, unaryParallelOutputAddress,
    Equiv.symm_apply_apply, unaryDecoderExactGates, Nat.mul_comm]

theorem decoderOutputWords_cell
    (N M : ℕ) (hM : 2 ≤ M)
    (coordinate : Fin N)
    (bit : Fin (Nat.size M)) :
    (decoderOutputWords N M)[(finProdFinEquiv (coordinate, bit)).val]'(by
      simpa [decoderOutputWords] using (finProdFinEquiv (coordinate, bit)).isLt) =
      decoderOutputAddress M coordinate.val bit.val := by
  simp only [decoderOutputWords, List.getElem_ofFn]
  change unaryParallelOutputAddress N M (finProdFinEquiv (coordinate, bit)) =
    decoderOutputAddress M coordinate.val bit.val
  exact (unaryParallelOutputAddress_eq N M hM
    (finProdFinEquiv (coordinate, bit))).trans
      (decoderOutputAddress_typed hM coordinate bit).symm

theorem decoderOutputWords_length
    (N M : ℕ) :
    (decoderOutputWords N M).length =
      N * Nat.size M := by
  simp [decoderOutputWords]

end StrongSpernerDecoderOutputMapNumeric
end FairDivision.FE.Hardness
