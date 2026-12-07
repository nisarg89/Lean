module
public import GameTheoryComplexity.Backend.EndOfLineSourceFlags

/-! The existing native decoder definition, independent of its cost proof.
RawEndOfLineReduction publicly imports this exact unique declaration owner. -/
@[expose] public section
namespace GameTheory.Complexity.Backend
open _root_.Complexity _root_.Complexity.Cobham

/-- Keep genuine endpoints, and recover a broken first link at the origin. -/
def rawToEndpointDecode (v : Fin 2 → List Bool) : List Bool :=
  caseBit₀ (endOfLineSourceFlag (v 0)) (v 1)
    (caseBit₀ (rawEndOfLineSourceFlag (v 0)) (endOfLineOrigin (v 0)) (v 1))

end GameTheory.Complexity.Backend
