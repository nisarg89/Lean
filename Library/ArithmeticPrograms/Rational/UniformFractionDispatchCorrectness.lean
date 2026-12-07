import ArithmeticPrograms.Rational.UniformFractionNative
import ArithmeticPrograms.Rational.UniformRationalInstructionFrame

/-! Exact construction agreement for dynamically selected rational macros.
The source tag comes from an actual finite table reader. All fourteen
branches reuse the same fixed-template theorem. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformFractionTemplate

open Complexity Std.Sat AIGRawBuilder AIGExpression RationalAIGMacros
open UniformCompilerTemplate UniformNatTable

variable {K U W : ℕ}

theorem compileInstruction_correct (backend : WordBackend) (hBackend : backend.Correct)
    (opcode : Word → ℕ) (aig : AIG (Fin K)) (data : Word)
    (hTag : opcode (pair (UniformAIG.encode W aig) data) = slot data (4 + 3 * (1 + 2 * U)))
    (hU : wordWidth data = U)
    (hValid : ((instruction (slot data (4 + 3 * (1 + 2 * U)))).native U data).Valid aig)
    (hSign : slot data (4 + 3 * (1 + 2 * U)) = 0 → slot data 1 ≤ 1)
    (hRoom : K + U + 2 * (aig.decls.size + primitiveBudget U * 1001 + 10) ≤ W) :
    compileInstruction backend opcode (pair (UniformAIG.encode W aig) data) =
      runCode W ((nativeInstruction (U := U) (slot data (4 + 3 * (1 + 2 * U))) data).compile aig) := by
  rw [compileInstruction_eq, hTag]
  let tag := slot data (4 + 3 * (1 + 2 * U))
  have hNodes : (instruction tag).nodeCount + 1 ≤ 1001 := by
    have := instruction_nodeCount tag
    omega
  have hSpace := Nat.mul_le_mul_left (primitiveBudget U) hNodes
  rw [(instruction tag).compile_correct (W := W) backend hBackend aig data hU hValid (by omega)]
  exact congrArg (runCode W) (instruction_native_compile tag data hU hSign aig)

/-- The actual prepared opcode reader satisfies the dynamic dispatch
identity without an extra parser correctness assumption. -/
theorem preparedOpcode_code (aig : AIG (Fin K)) (data : Word)
    (hU : wordWidth data = U) :
    UniformRationalInstructionFrame.preparedOpcode (pair (UniformAIG.encode W aig) data) =
      slot data (4 + 3 * (1 + 2 * U)) := by
  simp only [UniformRationalInstructionFrame.preparedOpcode, pairSnd_pair]
  rw [show slot data 0 = U from hU]

end FairDivision.Optimization.UniformFractionTemplate
