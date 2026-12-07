module

public import GameTheoryComplexity.PPAD.Defs
public import GameTheoryComplexity.Backend.SearchReduction

/-! Exact existing PPAD membership transport, moved unchanged from the broad
PPAD facade. It needs only the class definition and actual reduction composition;
no global EOL verifier, circuit normalizer or totality theorem is used. -/

@[expose] public section
namespace GameTheory.Complexity
open _root_.Complexity Backend

/-- A certified reduction transports membership when source FNP is supplied. -/
theorem PPAD.of_reduction {R T : List Bool → List Bool → Prop}
    (a : SearchReduction R T) (hR : R ∈ FNP) (hT : T ∈ PPAD) : R ∈ PPAD := by
  obtain ⟨b⟩ := hT.2
  exact ⟨hR, ⟨a.trans b⟩⟩

end GameTheory.Complexity

#print axioms GameTheory.Complexity.PPAD.of_reduction
