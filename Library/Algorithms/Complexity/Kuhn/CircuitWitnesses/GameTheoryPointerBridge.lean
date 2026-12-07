module

public import GameTheoryComplexity.Backend.PointerCircuitGeneration

/-!
# Optional uniform pointer-to-circuit bridge for FE Section 4

This leaf is intentionally outside `FairDivision.FE.Certificate`.  It records
an exact-version, standard-axiom-audited external compiler that can turn
*proved* uniform polynomial-time FE word pointers into serialized
End-of-Line circuits.  The eventual FE reduction must still provide the FP
proofs, fixed-width preservation, source promise, and every-answer decoder.

`GameTheoryComplexity` commit `656cabb49b0c7df09d90063d49404df569fa6870`
was tested in an isolated Lake project on Lean/Mathlib 4.35.0 together with
FE's existing fixed-point package.  This main-project file remains a draft
until the optional dependency is added to the FE build manifest.
-/

set_option autoImplicit false

@[expose] public section

namespace FairDivision.FE

/-- Exactly the machine-level inputs needed to compile FE's predecessor and
successor word functions.  These are obligations, not axioms or claims that
the current mathematical Sperner graph already runs in polynomial time. -/
structure FPWordPointerPair where
  ruler : List Bool → List Bool
  predecessor : List Bool → List Bool → List Bool
  successor : List Bool → List Bool → List Bool
  rulerFP : ruler ∈ Complexity.FP
  predecessorFP :
    (fun z => predecessor (Complexity.pairFst z) (Complexity.pairSnd z)) ∈
      Complexity.FP
  successorFP :
    (fun z => successor (Complexity.pairFst z) (Complexity.pairSnd z)) ∈
      Complexity.FP
  predecessorLength : ∀ input vertex,
    (predecessor input vertex).length = vertex.length
  successorLength : ∀ input vertex,
    (successor input vertex).length = vertex.length

/-- The external compiler emits an FP-constructible, circuit-encoded EOL
instance with exact pointwise agreement at the positive ruler width. -/
theorem FPWordPointerPair.compile (P : FPWordPointerPair) :
    ∃ f : List Bool → List Bool, f ∈ Complexity.FP ∧
      ∀ input, 0 < (P.ruler input).length →
        GameTheory.Complexity.Backend.endOfLineWidth (f input) =
          (P.ruler input).length ∧
        ∀ vertex, vertex.length = (P.ruler input).length →
          GameTheory.Complexity.Backend.endOfLinePredecessor (f input) vertex =
            P.predecessor input vertex ∧
          GameTheory.Complexity.Backend.endOfLineSuccessor (f input) vertex =
            P.successor input vertex :=
  GameTheory.Complexity.Backend.exists_pointerCircuitInstance
    P.ruler P.predecessor P.successor P.rulerFP P.predecessorFP
      P.successorFP P.predecessorLength P.successorLength

#print axioms FairDivision.FE.FPWordPointerPair.compile

end FairDivision.FE
