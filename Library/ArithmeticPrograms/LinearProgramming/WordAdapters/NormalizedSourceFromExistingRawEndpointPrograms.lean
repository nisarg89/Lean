import ArithmeticPrograms.LinearProgramming.WordAdapters.NormalizedSourceFromExistingRawEndpoint
import Complexitylib.Classes.P.Cobham
import Complexitylib.Classes.P.Cobham.Internal.Algebra

/-!
# Exact remaining runtime services of the native raw-to-endpoint decoder

Only the two ACTUAL source-flag functions need cost proofs here. Origin
emission is the already existing unary-length multiplication operation;
branching and tuple transport reuse Cobham. No new circuit interpreter or
verifier is introduced. This is the native decoder FPn proof with its flag
runtime children explicit, keeping the same tuple encoding and word function.
-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedSourceFromExisting

open _root_.Complexity _root_.Complexity.Cobham
open GameTheory.Complexity GameTheory.Complexity.Backend

/-- Conditional only on polynomial computation of the actual endpoint and
raw source flags. Semantic flag meaning is already proved by their owner. -/
theorem native_raw_endpoint_decoder_FPn_of_source_flags
    (hEndpoint : endOfLineSourceFlag ∈ FP)
    (hRaw : rawEndOfLineSourceFlag ∈ FP) : FPn rawToEndpointDecode := by
  let g := fun z => rawToEndpointDecode ![pairSnd z, pairSnd (pairFst z)]
  have hv : (fun z => pairSnd (pairFst z)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hOrigin : (fun z => endOfLineOrigin (pairSnd z)) ∈ FP := by
    have h := mulLenFn_mem_FP (constFn_mem_FP [false])
      (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul,
      Function.comp_def, endOfLineOrigin, endOfLineWidth] using h
  have hInner : (fun z => caseBit₀ (rawEndOfLineSourceFlag (pairSnd z))
      (endOfLineOrigin (pairSnd z)) (pairSnd (pairFst z))) ∈ FP :=
    CobhamFP_subset_FP (Cobham.iteFn
      (FP_subset_CobhamFP (mem_FP_comp pairSnd_mem_FP hRaw))
      (FP_subset_CobhamFP hOrigin) (FP_subset_CobhamFP hv))
  have hg : g ∈ FP := by
    exact CobhamFP_subset_FP (Cobham.iteFn
      (FP_subset_CobhamFP (mem_FP_comp pairSnd_mem_FP hEndpoint))
      (FP_subset_CobhamFP hv) (FP_subset_CobhamFP hInner))
  refine ⟨g, hg, fun v => ?_⟩
  simp [g, rawToEndpointDecode, encodeVec, Fin.tail]

/-- The standard upstream bridge is fully assembled conditional on precisely
the two native source-flag cost services, without raw/endpoint FNP proofs. -/
def raw_to_endpoint_of_source_flags
    (hEndpoint : endOfLineSourceFlag ∈ FP)
    (hRaw : rawEndOfLineSourceFlag ∈ FP) :
    SearchReduction rawEndOfLineRelation endOfLineRelation :=
  raw_to_endpoint_of_decoder_FPn (native_raw_endpoint_decoder_FPn_of_source_flags hEndpoint hRaw)

theorem endpoint_hardness_of_native_source_flags
    (hEndpoint : endOfLineSourceFlag ∈ FP)
    (hRaw : rawEndOfLineSourceFlag ∈ FP) : PPADHard endOfLineRelation :=
  endpoint_hardness_of_native_decoder_FPn
    (native_raw_endpoint_decoder_FPn_of_source_flags hEndpoint hRaw)

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.native_raw_endpoint_decoder_FPn_of_source_flags
#print axioms FEBlueprint.NormalizedSourceFromExisting.raw_to_endpoint_of_source_flags
#print axioms FEBlueprint.NormalizedSourceFromExisting.endpoint_hardness_of_native_source_flags
