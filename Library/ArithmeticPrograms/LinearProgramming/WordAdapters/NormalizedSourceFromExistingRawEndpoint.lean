import GameTheoryComplexity.Backend.RawEndOfLineReductionDefs
import GameTheoryComplexity.Backend.SearchReduction
import GameTheoryComplexity.PPAD.Defs

/-!
# The native raw-to-endpoint reduction conditional only on decoder runtime

The actual native decoder definition has a unique proposed lightweight owner;
no copy of that definition or of the native source flags appears here. The
soundness proof below is the original native rawToEndpointReduction proof.
The remaining immediate computational child is exactly the FPn certificate
of THAT actual decoder. It does not require the full raw FNP verifier,
endpoint membership, or normalized-circuit construction.


-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedSourceFromExisting

open _root_.Complexity _root_.Complexity.Cobham
open GameTheory.Complexity GameTheory.Complexity.Backend

/-- Same native source and decoder, with its actual runtime child explicit. -/
def raw_to_endpoint_of_decoder_FPn
    (hDecode : FPn rawToEndpointDecode) :
    SearchReduction rawEndOfLineRelation endOfLineRelation where
  instanceMap := id
  instanceMap_mem_FP := id_mem_FP
  decode := rawToEndpointDecode
  decode_mem_FPn := hDecode
  sound := by
    intro input witness h
    rcases h with ⟨hsource, hlen, hne, hend⟩ | ⟨hsource, rfl⟩
    · have hf := (endOfLineSourceFlag_accept input).mpr hsource
      have hd : rawToEndpointDecode ![input, witness] = witness := by
        simp only [rawToEndpointDecode, Matrix.cons_val_zero, Matrix.cons_val_one, hf,
          caseBit₀_cons, Bool.cond_true]
      rw [hd]
      exact Or.inl ⟨⟨hsource.1, hsource.2.1⟩, hlen,
        GameTheory.Math.EndOfLine.endpoint_rawWitness _ _ hne hend⟩
    · have hf : endOfLineSourceFlag input = [false] :=
        (endOfLineSourceFlag_flag input).resolve_left
          (fun he => hsource ((endOfLineSourceFlag_accept input).mp he))
      by_cases hweak : rawEndOfLineSourceValid input
      · have hw := (rawEndOfLineSourceFlag_accept input).mpr hweak
        have hd : rawToEndpointDecode ![input, []] = endOfLineOrigin input := by
          simp only [rawToEndpointDecode, Matrix.cons_val_zero, Matrix.cons_val_one,
            hf, hw, caseBit₀_cons, Bool.cond_true, Bool.cond_false]
        rw [hd]
        refine Or.inl ⟨hweak, List.length_replicate, Or.inl ?_⟩
        intro hlink
        exact hsource ⟨hweak.1, hweak.2, hlink⟩
      · have hw : rawEndOfLineSourceFlag input = [false] :=
          (rawEndOfLineSourceFlag_flag input).resolve_left
            (fun he => hweak ((rawEndOfLineSourceFlag_accept input).mp he))
        have hd : rawToEndpointDecode ![input, []] = [] := by
          simp only [rawToEndpointDecode, Matrix.cons_val_zero, Matrix.cons_val_one,
            hf, hw, caseBit₀_cons, Bool.cond_false]
        exact Or.inr ⟨hweak, hd⟩


/-- The generic PPAD class composition closes once that native cost child is
supplied; no verifiability or totality hypotheses are added. -/
theorem endpoint_hardness_of_native_decoder_FPn
    (hDecode : FPn rawToEndpointDecode) : PPADHard endOfLineRelation := by
  intro R hR
  obtain ⟨upstream⟩ := hR.2
  exact ⟨upstream.trans (raw_to_endpoint_of_decoder_FPn hDecode)⟩

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.raw_to_endpoint_of_decoder_FPn
#print axioms FEBlueprint.NormalizedSourceFromExisting.endpoint_hardness_of_native_decoder_FPn
