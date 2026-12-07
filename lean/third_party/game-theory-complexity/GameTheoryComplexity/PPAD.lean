module

public import GameTheoryComplexity.PPAD.Defs
public import GameTheoryComplexity.PPAD.OfReduction

public import GameTheoryComplexity.Backend.RawEndOfLineReduction
public import GameTheoryComplexity.Backend.NormalizedEndOfLineReduction
public import GameTheoryComplexity.Backend.EndOfLineCircuitGeneration

@[expose] public section

/-! Polynomial search classification through the standard asymmetric End-of-Line
relation. Verifiability and balance are independent of solution-preserving
reductions, so membership includes the source's FNP certificate. -/

namespace GameTheory.Complexity

open _root_.Complexity
open Backend

/-- Every PPAD problem has short, efficiently verified witnesses and is total. -/
theorem PPAD.mem_TFNP {R : List Bool → List Bool → Prop} (h : R ∈ PPAD) : R ∈ TFNP := by
  obtain ⟨a⟩ := h.2
  exact a.mem_TFNP h.1 rawEndOfLineRelation_mem_TFNP

/-- Standard End-of-Line is complete for the class it defines. -/
theorem rawEndOfLineRelation_PPADComplete : PPADComplete rawEndOfLineRelation :=
  ⟨⟨rawEndOfLineRelation_mem_FNP, ⟨SearchReduction.refl _⟩⟩, fun _ h => h.2⟩

/-- Consistent-edge endpoint search is PPAD-hard through a certified identity
instance map and source-aware solution decoder. -/
theorem endOfLineRelation_PPADHard : PPADHard endOfLineRelation := by
  intro T hT
  obtain ⟨a⟩ := hT.2
  exact ⟨a.trans rawToEndpointReduction⟩

/-- Uniformly generated normalized circuits give an actual polynomial instance
map to standard raw End-of-Line; every target answer is retained. -/
theorem endOfLineRelation_mem_PPAD : endOfLineRelation ∈ PPAD := by
  obtain ⟨f, hf, hvalid, hinvalid⟩ := exists_normalizedEndOfLineInstance
  exact ⟨endOfLineRelation_mem_FNP,
    ⟨endpointToRawReductionOfNormalization f hf hvalid hinvalid⟩⟩

/-- Consistent-edge endpoint search is complete for standard PPAD. -/
theorem endOfLineRelation_PPADComplete : PPADComplete endOfLineRelation :=
  ⟨endOfLineRelation_mem_PPAD, endOfLineRelation_PPADHard⟩

end GameTheory.Complexity
