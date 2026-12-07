import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP
import ArithmeticPrograms.RAM.FiniteRamToTM
import Lax109476Proofs.RamUniformSolver

/-! A total FP function for the Lax solver on the native binary program word. -/
set_option autoImplicit false
namespace FairDivision.Optimization.UniformLaxSolverFP
open Lax759944.BinaryWordEncoding BooleanWordCodecsTM2 Complexity
private noncomputable def machine : FiniteTM2.FiniteComputer
    (fun xs : List ℕ => encode xs) encode Lax109476Proofs.RamUniformSolver.solve :=
  Classical.choice (FiniteRamToTM.of_ramPolytime Lax109476Proofs.RamUniformSolver.polynomial_time)
noncomputable def run := FiniteNaturalWordFP.symbolRun machine
theorem run_fp : run∈FP := FiniteNaturalWordFP.symbolRun_mem_FP machine
theorem run_exact (xs : List ℕ) : run (encodeSymbols (encode xs)) =
    encodeSymbols (encode (Lax109476Proofs.RamUniformSolver.solve xs)) :=
  FiniteNaturalWordFP.symbolRun_agreement machine xs
end FairDivision.Optimization.UniformLaxSolverFP
