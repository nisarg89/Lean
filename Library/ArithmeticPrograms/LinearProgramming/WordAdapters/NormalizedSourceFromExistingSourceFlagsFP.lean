import ArithmeticPrograms.LinearProgramming.WordAdapters.NormalizedSourceFromExistingRawEndpointPrograms
import Complexitylib.Classes.Containments.Internal.FPBridge

/-!
# Native EOL source tests from actual pointer computation

The first parent exposes exactly the existing predecessor/successor paired
word functions and origin function as its computational children. The second
constructs those functions from the ACTUAL existing circuit-vector evaluator.
All flag functions retain their unique native definitions. Boolean operations,
pairing, unary origin emission and composition come from Complexitylib.

No raw or endpoint FNP theorem, full search verifier, normalized circuit
constructor or alternative pointer encoding appears in these parents.
-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedSourceFromExisting

open _root_.Complexity _root_.Complexity.Cobham
open GameTheory.Complexity GameTheory.Complexity.Backend

/-- These are exactly the two native paired pointer programs and native
origin word. Their simple flag composition is independent of FNP proofs. -/
theorem native_source_flags_FP_of_pointer_services
    (hPred : (fun z => endOfLinePredecessor (pairFst z) (pairSnd z)) ∈ FP)
    (hSucc : (fun z => endOfLineSuccessor (pairFst z) (pairSnd z)) ∈ FP)
    (hOrigin : endOfLineOrigin ∈ FP) :
    endOfLineSourceFlag ∈ FP ∧ rawEndOfLineSourceFlag ∈ FP := by
  have hp : (fun z => endOfLinePredecessor z (endOfLineOrigin z)) ∈ FP := by
    have h := mem_FP_comp (pairFn_mem_FP id_mem_FP hOrigin) hPred
    simpa only [Function.comp_def, pairFst_pair, pairSnd_pair, id] using h
  have hs : (fun z => endOfLineSuccessor z (endOfLineOrigin z)) ∈ FP := by
    have h := mem_FP_comp (pairFn_mem_FP id_mem_FP hOrigin) hSucc
    simpa only [Function.comp_def, pairFst_pair, pairSnd_pair, id] using h
  have hps : (fun z => endOfLinePredecessor z
      (endOfLineSuccessor z (endOfLineOrigin z))) ∈ FP := by
    have h := mem_FP_comp (pairFn_mem_FP id_mem_FP hs) hPred
    simpa only [Function.comp_def, pairFst_pair, pairSnd_pair, id] using h
  have hpFlag := eqFlagFn_mem_FP hp hOrigin
  have hsFlag := notBitFn_mem_FP (eqFlagFn_mem_FP hs hOrigin)
  constructor
  · exact andBitFn_mem_FP hpFlag
      (andBitFn_mem_FP hsFlag (eqFlagFn_mem_FP hps hOrigin))
  · exact andBitFn_mem_FP hpFlag hsFlag

/-- The actual vector evaluator is the sole immediate circuit-runtime child.
This is its existing native evaluateCircuitVector_pair_mem_FP statement,
kept explicit until that exact provider is checked. -/
theorem native_pointer_services_of_vector
    (hVector : (fun z => evaluateCircuitVector (pairFst z) (pairSnd z)) ∈ FP) :
    ((fun z => endOfLinePredecessor (pairFst z) (pairSnd z)) ∈ FP) ∧
    ((fun z => endOfLineSuccessor (pairFst z) (pairSnd z)) ∈ FP) ∧
    endOfLineOrigin ∈ FP := by
  have hpCodes : (fun z => pairFst (pairSnd (pairFst z))) ∈ FP :=
    mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairFst_mem_FP
  have hsCodes : (fun z => pairSnd (pairSnd (pairFst z))) ∈ FP :=
    mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP
  constructor
  · have h := mem_FP_comp (pairFn_mem_FP hpCodes pairSnd_mem_FP) hVector
    simpa only [Function.comp_def, pairFst_pair, pairSnd_pair,
      endOfLinePredecessor] using h
  constructor
  · have h := mem_FP_comp (pairFn_mem_FP hsCodes pairSnd_mem_FP) hVector
    simpa only [Function.comp_def, pairFst_pair, pairSnd_pair,
      endOfLineSuccessor] using h
  · change (fun z : List Bool => List.replicate (pairFst z).length false) ∈ FP
    have h := mulLenFn_mem_FP (constFn_mem_FP [false]) pairFst_mem_FP
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul] using h

/-- Exact flag programs, costed by the single existing vector-machine child. -/
theorem native_source_flags_FP_of_vector
    (hVector : (fun z => evaluateCircuitVector (pairFst z) (pairSnd z)) ∈ FP) :
    endOfLineSourceFlag ∈ FP ∧ rawEndOfLineSourceFlag ∈ FP := by
  obtain ⟨hPred, hSucc, hOrigin⟩ := native_pointer_services_of_vector hVector
  exact native_source_flags_FP_of_pointer_services hPred hSucc hOrigin

/-- Standard raw-to-endpoint reduction with only the ACTUAL native circuit
vector runtime child still open. All semantics are discharged above. -/
def raw_to_endpoint_of_vector
    (hVector : (fun z => evaluateCircuitVector (pairFst z) (pairSnd z)) ∈ FP) :
    SearchReduction rawEndOfLineRelation endOfLineRelation :=
  let flags := native_source_flags_FP_of_vector hVector
  raw_to_endpoint_of_source_flags flags.1 flags.2

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.native_source_flags_FP_of_pointer_services
#print axioms FEBlueprint.NormalizedSourceFromExisting.native_pointer_services_of_vector
#print axioms FEBlueprint.NormalizedSourceFromExisting.native_source_flags_FP_of_vector
#print axioms FEBlueprint.NormalizedSourceFromExisting.raw_to_endpoint_of_vector
