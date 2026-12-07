import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCompositionEval
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelUnaryDecoder
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCircuitSource

/-!
# Succinct StrongSperner label circuit on unary inputs

The manuscript feeds each purified unary copy to the labeling
calculation. This module serially composes the actual polynomial unary
point decoder with the given succinct Boolean label circuit. Its
outputs are the raw label bits on the grid point represented by that
copy. The boundary-correction gates follow separately.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- One finite Boolean gate array for unary decoding followed by the
source label circuit. -/
def StrongSpernerCircuit.unaryRawLabelCircuit
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) :
    FairDivision.FE.BoolCircuit (N * M) N
      (N * unaryDecoderGates M + gates) :=
  (parallelUnaryDecoder N M hM).compose C.circuit

/-- All references in the composed array point backward. -/
theorem StrongSpernerCircuit.unaryRawLabelCircuit_wellScoped
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) :
    (C.unaryRawLabelCircuit hM).WellScoped := by
  exact FairDivision.FE.BoolCircuit.compose_wellScoped
    (parallelUnaryDecoder N M hM) C.circuit
    (parallelUnaryDecoder_wellScoped N M hM)
    C.circuitScoped

/-- On every Boolean unary word, the finite composed gate array
returns the source circuit's raw StrongSperner labels at the decoded
grid point. -/
theorem StrongSpernerCircuit.unaryRawLabelCircuit_eval
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (bits : Fin (N * M) → Bool)
    (i : Fin N) :
    (C.unaryRawLabelCircuit hM).eval bits i =
      C.rawLabel (unaryBooleanPoint hM bits) i := by
  rw [StrongSpernerCircuit.unaryRawLabelCircuit,
    FairDivision.FE.BoolCircuit.compose_eval
      (parallelUnaryDecoder N M hM) C.circuit
      (parallelUnaryDecoder_wellScoped N M hM)
      C.circuitScoped bits]
  have hpoint :
      (parallelUnaryDecoder N M hM).eval bits =
        unaryBooleanPointInput hM bits := by
    funext address
    exact parallelUnaryDecoder_eval hM bits address
  rw [hpoint]
  rfl

/-- The Boolean gate count remains polynomial in the unary input
length and the original label-circuit gate count. -/
theorem StrongSpernerCircuit.unaryRawLabelCircuit_gateCount
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) :
    N * unaryDecoderGates M + gates =
      N * (M + 2 * (M + 1) * (M + 1) +
        2 * (M + 1) + Nat.size M * (M + 1)) + gates := by
  rw [unaryDecoderGates_formula]

end FairDivision.FE.Hardness
