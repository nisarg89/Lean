import ArithmeticPrograms.LinearProgramming.WordAdapters.NormalizedSourceFromExistingSourceFlagsFP
import Complexitylib.Classes.PCP.Internal.BitwiseFP
import Complexitylib.Classes.P.Preimage
import Complexitylib.Classes.P.Pairing

/-!
# Native circuit-vector FP from standard scalar circuit evaluation

This is the existing CircuitVectorMachine argument, specialized to its actual
runtime deliverable: select the indexed scalar code, evaluate one bit, and
use the existing bitwise FP theorem. Its scalar child is the EXACT unfolded
`CircuitCode.circuitEvalLanguage ∈ P` statement. That alias currently resides
in an unavailable machine-definition facade, so we state its existing body
rather than import a whole machine just to name a set.

The current native scalar provider is CircuitCode.Machine in
Complexitylib.Circuits.Encoding.Machine.Core, which proves a quadratic bound.
Only polynomial membership is required here. The scalar theorem remains an
explicit unclosed external child until its actual provider is checked.
-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedSourceFromExisting

open _root_.Complexity
open GameTheory.Complexity GameTheory.Complexity.Backend

/-- No uniform quadratic bound, typed encoding theorem or FNP verifier is
needed: only the actual scalar circuit-evaluation language's P certificate. -/
theorem native_vector_FP_of_scalar_evaluation
    (hScalar : ({z : List Bool | CircuitCode.evalFamilyPair? z = some true} : Language) ∈ P) :
    (fun z => evaluateCircuitVector (pairFst z) (pairSnd z)) ∈ FP := by
  let query : List Bool → List Bool := fun z =>
    pair (circuitVectorCodeAt (pairFst (pairFst z)) (pairSnd z).length)
      (pairSnd (pairFst z))
  have hSkip : ∀ (bits : List Bool) (i : ℕ),
      (pairSnd^[i] bits).length ≤ bits.length := by
    intro bits i
    induction i with
    | zero => rfl
    | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (pairSnd_length_le _).trans ih
  have hQuery : query ∈ FP := by
    have hCodes : (fun z => pairFst (pairFst z)) ∈ FP :=
      mem_FP_comp pairFst_mem_FP pairFst_mem_FP
    have hTail : (fun z => pairSnd^[(pairSnd z).length] (pairFst (pairFst z))) ∈ FP :=
      Cobham.iterate_mem_FP pairSnd_mem_FP hCodes pairSnd_mem_FP hCodes
        (fun z i _ => hSkip _ i)
    exact Cobham.pairFn_mem_FP (mem_FP_comp hTail pairFst_mem_FP)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  have hLength : (fun z => List.replicate (pairSnd z).length true) ∈ FP :=
    mem_FP_comp pairSnd_mem_FP unaryLength_mem_FP
  apply bitwise_mem_FP_of_mem_P hLength (mem_P_preimage hQuery hScalar)
  intro x i
  change CircuitCode.evalFamilyPair? (query (pair x (List.replicate i true))) = some true ↔ _
  simp only [query, pairFst_pair, pairSnd_pair, List.length_replicate,
    CircuitCode.evalFamilyPair?, unpair?_pair, Option.bind_some]
  cases CircuitCode.evalFamilyCode (circuitVectorCodeAt (pairFst x) i) (pairSnd x) with
  | none => simp
  | some b => cases b <;> simp

/-- All standard raw-to-endpoint composition is assembled with only the
existing scalar circuit-language runtime theorem still open. -/
def raw_to_endpoint_of_scalar_evaluation
    (hScalar : ({z : List Bool | CircuitCode.evalFamilyPair? z = some true} : Language) ∈ P) :
    SearchReduction rawEndOfLineRelation endOfLineRelation :=
  raw_to_endpoint_of_vector (native_vector_FP_of_scalar_evaluation hScalar)

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.native_vector_FP_of_scalar_evaluation
#print axioms FEBlueprint.NormalizedSourceFromExisting.raw_to_endpoint_of_scalar_evaluation
