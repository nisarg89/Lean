import ArithmeticPrograms.CircuitCompiler.UniformBitblastMultiplication

/-!
# The actual total FP word backend and exact native constructor certificate

The six fields are concrete protected finite-word algorithms with actual
FP witnesses. Their agreement compares the emitted finite words with the
literal existing Std construction, including complete graph caches. No
word-operator oracle, runtime assumption, or extensional replacement is
part of this interface.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBitblast

open UniformCompilerTemplate

/-- Exact native agreement of all six actual all-word FP handlers. -/
theorem backend_correct : WordBackend.Correct backend := by
  unfold backend
  constructor <;> dsimp only
  · intro K U W aig a b hRoom ha hb
    exact UniformBitblastAddition.add_correct (K := K) (U := U) (W := W) aig a b hRoom ha hb
  · intro K U W aig a b hRoom ha hb
    exact UniformBitblastSubtraction.sub_correct (K := K) (U := U) (W := W) aig a b hRoom ha hb
  · intro K U W aig a b hRoom ha hb
    exact UniformBitblastMultiplication.mul_correct (K := K) (U := U) (W := W) aig a b hRoom ha hb
  · intro K U W aig a b hRoom ha hb
    exact UniformBitblastEquality.equal_correct (K := K) (U := U) (W := W) aig a b hRoom ha hb
  · intro K U W aig a b hRoom ha hb
    exact UniformBitblastComparison.less_correct (K := K) (U := U) (W := W) aig a b hRoom ha hb
  · intro K U W aig c a b hRoom hc ha hb
    exact UniformBitblastMapCorrectness.select_correct (K := K) (U := U) (W := W) aig c a b hRoom hc ha hb

end FairDivision.Optimization.UniformBitblast
