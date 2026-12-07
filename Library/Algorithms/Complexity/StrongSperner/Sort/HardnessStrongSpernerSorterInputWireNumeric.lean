import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterAssembly
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockNumericAddresses
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelNumericGateArrays
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryGateNumeric
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterScheduleWords
import Mathlib.Tactic

/-!
# Arithmetic address of a label copy entering the paper sorter

Every corrected unary label output is the fourth boundary gate, a
Boolean disjunction.  Its Pure-Circuit result is therefore slot five
of its nine-wire block.  The physical wire-map initializer can compute
this address from coordinate and copy counters alone.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterInputWireNumeric

open StrongSpernerBoolBlockNumericAddresses
open StrongSpernerParallelNumericGateArrays
open StrongSpernerRawGateArraysRAM
open StrongSpernerUnaryGateNumeric

/-- The wire base before all Boolean simulation blocks. -/
def labelBoolWireBase (N M q : ℕ) : ℕ :=
  (12 + (N * M) * 2) +
    (N * M) * (q * 2)

/-- Output gate of the corrected unary label circuit. -/
def correctedOutputAddress
    (N M gates coordinate : ℕ) : ℕ :=
  N * unaryDecoderGates M + gates +
    4 * coordinate + 3

/-- Numeric input wire for one sorter coordinate/copy pair. -/
def sorterInputWireAddress
    (N M gates q coordinate copy : ℕ) : ℕ :=
  labelBoolWireBase N M q +
    9 *
      ((N * unaryDecoderGates M + gates + N * 4) *
        copy +
        correctedOutputAddress N M gates coordinate) +
    5

private theorem correctedOutput_gate_disj
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N) :
    ∃ a b,
      (C.unaryCorrectedLabelCircuit hM).gate
        ((C.unaryCorrectedLabelCircuit hM).output coordinate) =
        FairDivision.FE.BoolGate.disj a b := by
  refine ⟨unaryCorrectedBlockGate
      (rawGates := C.unaryRawGates) coordinate 0,
    unaryCorrectedBlockGate
      (rawGates := C.unaryRawGates) coordinate 2, ?_⟩
  simp [StrongSpernerCircuit.unaryCorrectedLabelCircuit, unaryCorrectedBlockGate]

/-- Typed label output addresses agree with the arithmetic formula. -/
theorem labelStageOutputWireAt_numeric
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N)
    (copy : Fin (q + 1)) :
    (C.labelStageOutputWireAt hM
      coordinate copy).val =
      sorterInputWireAddress N M gates q
        coordinate.val copy.val := by
  let Q := C.unaryCorrectedLabelCircuit hM
  let P := parallelBoolCircuit (q + 1) Q
  let output : Fin ((q + 1) *
      C.correctedUnaryGates) :=
    P.output
      (finProdFinEquiv (copy, coordinate))
  have hOutput : output =
      finProdFinEquiv
        (copy, Q.output coordinate) := by
    exact parallelBoolCircuit_output Q copy coordinate
  have hGate : P.gate output =
      parallelBoolGate copy
        (Q.gate (Q.output coordinate)) := by
    rw [hOutput]
    simp only [P, parallelBoolCircuit, Equiv.symm_apply_apply]
  obtain ⟨a, b, hDisj⟩ :=
    correctedOutput_gate_disj C hM coordinate
  have hKind : boolKind (P.gate output) = 5 := by
    rw [hGate, hDisj]
    rfl
  unfold StrongSpernerCircuit.labelStageOutputWireAt
  change (boolBlockGateWire
    (baseWires := labelBoolWireBase N M q)
    P output).val =
      sorterInputWireAddress N M gates q
        coordinate.val copy.val
  rw [boolBlockGateWire_numeric]
  rw [hKind]
  have hOutputVal : output.val =
      (Q.output coordinate).val +
        C.correctedUnaryGates * copy.val := by
    rw [hOutput]
    exact finProdFinEquiv_numeric
      copy (Q.output coordinate)
  rw [hOutputVal]
  have hCorrectedOutput :
      (Q.output coordinate).val =
        correctedOutputAddress N M gates
          coordinate.val := by
    simp [Q, StrongSpernerCircuit.unaryCorrectedLabelCircuit,
      correctedOutputAddress,
      unaryCorrectedBlockGate_numeric,
      StrongSpernerCircuit.unaryRawGates]
  rw [hCorrectedOutput]
  simp [sorterInputWireAddress,
    labelBoolWireBase,
    StrongSpernerCircuit.correctedUnaryGates,
    StrongSpernerCircuit.unaryRawGates,
    resultSlot]
  ring

end StrongSpernerSorterInputWireNumeric
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterInputWireNumeric

open StrongSpernerSorterScheduleWords

/-- Complete numeric initial current-wire array for one coordinate. -/
def sorterInputWireWords
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (coordinate : Fin N) : List ℕ :=
  List.ofFn fun copy : Fin (q + 1) =>
    sorterInputWireAddress N M gates q
      coordinate.val copy.val

theorem sorterInputWireWords_length
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (coordinate : Fin N) :
    (sorterInputWireWords C q coordinate).length =
      q + 1 := by
  simp [sorterInputWireWords]

theorem sorterInputWireWords_at
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (coordinate : Fin N)
    (copy : Fin (q + 1)) :
    (sorterInputWireWords C q coordinate)[copy.val]'(by
      simpa [sorterInputWireWords_length] using copy.isLt) =
      sorterInputWireAddress N M gates q
        coordinate.val copy.val := by
  simp only [sorterInputWireWords, List.getElem_ofFn]

/-- Initial numeric wire-map content is exactly the symbolic input map
of the semantic parallel sorter. -/
theorem sorterInputWireWords_eq_wireWords
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (coordinate : Fin N) :
    sorterInputWireWords C q coordinate =
      StrongSpernerSorterScheduleWords.wireWords
        (parallelSorterBefore
          (C.labelStageOutputWireAt (q := q) hM)
          coordinate) := by
  apply List.ext_getElem
  · simp [sorterInputWireWords,
      StrongSpernerSorterScheduleWords.wireWords]
  · intro j hj hk
    let copy : Fin (q + 1) :=
      ⟨j, by simpa [sorterInputWireWords_length]
        using hj⟩
    rw [sorterInputWireWords_at C q coordinate copy]
    simp only [StrongSpernerSorterScheduleWords.wireWords, List.getElem_ofFn]
    change sorterInputWireAddress N M gates q
      coordinate.val copy.val =
      (parallelSorterBefore
        (C.labelStageOutputWireAt (q := q) hM)
        coordinate copy).val
    rw [← labelStageOutputWireAt_numeric
      C hM coordinate copy]
    simp [parallelSorterBefore,
      parallelSorterOldWire,
      parallelSorterWireCode]

end StrongSpernerSorterInputWireNumeric
end FairDivision.FE.Hardness
