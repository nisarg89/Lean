import Algorithms.Complexity.Kuhn.CircuitWitnesses.GameTheoryPointerBridge
import Algorithms.Complexity.Kuhn.CircuitWitnesses.GameTheorySourceFlipFP

/-!
# Uniform FP closure under FE source-bit pointer conjugation

The external EOL origin is all zero, while FE's raw graph source has one
leading true bit. This module transports any already FP two-argument pointer
pair through the exact first-bit involution, preserving uniform FP membership
on the packed input/vertex interface expected by GameTheory's compiler.
It does not prove that FE's own semantic pointers have FP implementations.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Complexity

/-- Conjugating a uniformly FP two-argument pointer by FE's first-bit flip
keeps the packed two-argument function in `FP`. -/
private theorem packedSourceConjugate_mem_FP
    (p : List Bool → List Bool → List Bool)
    (hp : (fun z => p (pairFst z) (pairSnd z)) ∈ FP) :
    (fun z => kuhnConjugateSourceBit (p (pairFst z)) (pairSnd z)) ∈ FP := by
  have hfst : (fun z : List Bool => pairFst z) ∈ FP :=
    Cobham.fstBlock_mem_FP
  have hsnd : (fun z : List Bool => pairSnd z) ∈ FP :=
    Cobham.sndBlock_mem_FP
  have hflipSnd := mem_FP_comp hsnd kuhnFlipSourceBit_mem_FP
  have hargs := Cobham.pairFn_mem_FP hfst hflipSnd
  have hinner := mem_FP_comp hargs hp
  have houter := mem_FP_comp hinner kuhnFlipSourceBit_mem_FP
  exact mem_FP_of_eq houter (by intro z; simp [Function.comp,
    kuhnConjugateSourceBit])

/-- Source-bit conjugation of a uniform pointer pair preserves all premises
of GameTheory's generic pointer-to-circuit compiler. -/
def FPWordPointerPair.sourceConjugate (P : FPWordPointerPair) :
    FPWordPointerPair where
  ruler := P.ruler
  predecessor := fun input vertex =>
    kuhnConjugateSourceBit (P.predecessor input) vertex
  successor := fun input vertex =>
    kuhnConjugateSourceBit (P.successor input) vertex
  rulerFP := P.rulerFP
  predecessorFP := packedSourceConjugate_mem_FP P.predecessor P.predecessorFP
  successorFP := packedSourceConjugate_mem_FP P.successor P.successorFP
  predecessorLength := by
    intro input vertex
    exact kuhnConjugateSourceBit_length (P.predecessor input)
      (fun l => P.predecessorLength input l) vertex
  successorLength := by
    intro input vertex
    exact kuhnConjugateSourceBit_length (P.successor input)
      (fun l => P.successorLength input l) vertex

end FairDivision.FE
