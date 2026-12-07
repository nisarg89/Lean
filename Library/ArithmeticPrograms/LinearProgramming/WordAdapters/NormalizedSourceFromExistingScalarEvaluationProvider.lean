import ArithmeticPrograms.LinearProgramming.WordAdapters.NormalizedSourceFromExistingVectorFP
import Complexitylib.Circuits.Encoding.Machine.Core

/-!
# Existing upstream scalar evaluator provider for the standard EOL bridge

The imported Core certificate is an unchanged existing upstream proof:
SamuelSchlesinger/complexitylib@257ad90ec5f547894cc20f27bd828839b1bf7bbf,
Complexitylib/Circuits/Encoding/Machine/Core.lean,
SHA256 870f60267c43d7585072df85932cebe3c737834f2920f89a60ff919f2f395e81.
Its actual total machine and quadratic runtime theorem give the weaker P
membership needed here. No new circuit evaluator or runtime proof is written.

Preflight remains until the actual imported Core proof closure is checked.
This source file's existence is not a claim that the native provider passed.
-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedSourceFromExisting

open _root_.Complexity
open GameTheory.Complexity GameTheory.Complexity.Backend

/-- Exactly the native P witness already used by CircuitVectorMachine, stated
with the scalar language's unfolded existing semantics. -/
theorem native_scalar_evaluation_mem_P :
    ({z : List Bool | CircuitCode.evalFamilyPair? z = some true} : Language) ∈ P := by
  change CircuitCode.circuitEvalLanguage ∈ P
  apply Set.mem_iUnion.mpr
  exact ⟨2, CircuitCode.Machine.workTapeCount, CircuitCode.Machine.evalFamilyTM,
    CircuitCode.Machine.evalFamilyTime, CircuitCode.Machine.evalFamilyTM_decidesInTime,
    CircuitCode.Machine.evalFamilyTime_bigO_quadratic⟩

/-- Actual standard bridge, with no unclosed child argument in this endpoint.
Its verification still requires checking the actual upstream Core import. -/
def native_raw_to_endpoint_reduction : SearchReduction rawEndOfLineRelation endOfLineRelation :=
  raw_to_endpoint_of_scalar_evaluation native_scalar_evaluation_mem_P

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.native_scalar_evaluation_mem_P
#print axioms FEBlueprint.NormalizedSourceFromExisting.native_raw_to_endpoint_reduction
