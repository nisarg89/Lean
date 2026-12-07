import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairData
import Algorithms.Complexity.WordPrograms.HardnessPublicNaturalHeaderFP
import Complexitylib.Tactic.PolyTime

/-! The original FP source-retention adapter, independent of the market pipeline. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.PublicAnswerPairFP

open Complexity Complexity.Tactic.PolyTime

/-- Compute the intermediate source, retain the supplied answer, and emit
its exact public FE pair codec. -/
def withSource (f : Word → Word) (z : Word) : Word :=
  offsetHZAnswerPairBits (f (pairFst z),pairSnd z)

theorem withSource_mem_FP {f : Word → Word} (hf : f ∈ FP) : withSource f ∈ FP := by
  have hSource := mem_FP_comp Cobham.fstBlock_mem_FP hf
  have hHeader := lengthHeader_mem_FP (UnaryFn.length hSource)
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP hHeader
    (Cobham.appendFn_mem_FP hSource Cobham.sndBlock_mem_FP))
  intro z
  simp only [withSource, offsetHZAnswerPairBits, pureFanoutAnswerPairBits,
    List.append_assoc, Function.comp_apply]

@[simp] theorem withSource_on_pair (f : Word → Word) (x y : Word) :
    withSource f (pair x y) = offsetHZAnswerPairBits (f x,y) := by simp [withSource]

end FairDivision.FE.Hardness.PublicAnswerPairFP
