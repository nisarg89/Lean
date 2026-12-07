import ArithmeticPrograms.Machines.FiniteTM2Polytime
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerCanonicalTM2
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZNumericToBooleanTM2
import Algorithms.Complexity.BooleanCircuits.HardnessTM2HeterogeneousComposition

/-!
# Boolean output for the fixed FE Pure-Circuit answer writer

The existing physical answer writer emits the pinned numeric-symbol
encoding of zero/one Boolean assignment cells. The inverse finite TM2
makes its public output alphabet Boolean. Its exact input remains the
canonical numeric request `(n, n+4g, thresholdBits)`; constructing that
request uniformly from an arbitrary source circuit and threshold answer
belongs to the guarded public parser.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZCircuitAnswerBooleanOutputTM2

open Lax759944.BinaryWordEncoding
open CircuitAnswerCanonicalTM2

/-- The actual numeric answer writer followed by the finite inverse
alphabet transducer. -/
noncomputable def canonicalPublicAnswerFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun j : CircuitAnswerCanonicalTM2.Job =>
        encode (CircuitAnswerCanonicalTM2.inputWords j))
      (id : List Bool → List Bool)
      CircuitAnswerCanonicalTM2.answerBits := by
  let h := TM2HeterogeneousComposition.composeFinite
    CircuitAnswerCanonicalTM2.canonicalAnswerBooleanFiniteComputer
    HZNumericToBooleanTM2.numericToBooleanFiniteComputer
  simpa [Function.comp_def] using h

noncomputable def canonicalPublicAnswerTM2 :
    Turing.TM2ComputableInPolyTime
      (fun j : CircuitAnswerCanonicalTM2.Job =>
        encode (CircuitAnswerCanonicalTM2.inputWords j))
      (id : List Bool → List Bool)
      CircuitAnswerCanonicalTM2.answerBits :=
  canonicalPublicAnswerFiniteComputer.toTM2ComputableInPolyTime

theorem canonicalPublicAnswer_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun j : CircuitAnswerCanonicalTM2.Job =>
        encode (CircuitAnswerCanonicalTM2.inputWords j))
      (id : List Bool → List Bool)
      CircuitAnswerCanonicalTM2.answerBits :=
  ⟨canonicalPublicAnswerFiniteComputer⟩

end HZCircuitAnswerBooleanOutputTM2
end FairDivision.FE.Hardness
