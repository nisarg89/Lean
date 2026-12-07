import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerGoodTableRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterInputWireNumeric
import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerFirstSignScanRAM
import Mathlib.Tactic

/-!
# Direct label-wire reads and the paper first-sign predicate

On every good copy, the original closed assignment's label output
already equals the promised StrongSperner sign. Companion repair does
not change this output. The answer machine can test this one stored
wire value, rather than reevaluate the labeling circuit.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerLabelMeaning

open LiteralBitEmitterRAM
open StrongSpernerAnswerCopyAddresses
open StrongSpernerAnswerGoodTableRAM
open StrongSpernerSorterInputWireNumeric
open StrongSpernerFirstSignScanRAM

def labelWire {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (coordinate : Fin N)
    (copy : Fin (paperCopyCount N M)) :
    Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps (paperPurifyGates N M + 1)) * 5) :=
  parallelSorterOldWire (C.labelStageOutputWireAt hM coordinate
    ((paperCopyEquiv N M hN hM).symm copy))

theorem labelWire_numeric {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M)
    (coordinate : Fin N) (copy : Fin (paperCopyCount N M)) :
    (labelWire C hN hM coordinate copy).val =
      sorterInputWireAddress N M gates (paperPurifyGates N M) coordinate.val copy.val := by
  simpa [labelWire, parallelSorterOldWire, parallelSorterWireCode, paperCopyEquiv]
    using labelStageOutputWireAt_numeric C hM coordinate
      ((paperCopyEquiv N M hN hM).symm copy)

def labelCode {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (coordinate : Fin N) (copy : Fin (paperCopyCount N M)) : ℕ :=
  let D := strongSpernerPaperCircuitFin C hN hM
  valueCode (value (D.closedWireCode D.slotCode
    (D.oldTag (labelWire C hN hM coordinate copy))))

theorem assignmentWords_at_label {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (coordinate : Fin N) (copy : Fin (paperCopyCount N M)) :
    (assignmentWords value).getD
      (sorterInputWireAddress N M gates (paperPurifyGates N M) coordinate.val copy.val) 0 =
      labelCode C hN hM value coordinate copy := by
  rw [← labelWire_numeric C hN hM coordinate copy]
  let D := strongSpernerPaperCircuitFin C hN hM
  rw [← D.closedWireCode_old_numeric (labelWire C hN hM coordinate copy)]
  exact assignmentWords_at _ _

/-- Direct label reads are exact on every satisfying good copy. -/
theorem labelCode_on_good {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (hValue : (strongSpernerRestrictedPaperCircuitFin C hN hM).IsSolution value)
    (coordinate : Fin N) (copy : Fin (paperCopyCount N M))
    (hGood : copy ∈ C.paperSelectionGoodFin hN hM
      (C.restrictedPaperRawValueFin hN hM value)) :
    labelCode C hN hM value coordinate copy =
      bitWord ((C.promisedLabel hM).label
        (unaryPoint hM (C.paperSelectionCopiesFin hN hM
          (C.restrictedPaperRawValueFin hN hM value)) copy) coordinate) := by
  let raw := C.restrictedPaperRawValueFin hN hM value
  have hRaw : (strongSpernerPaperCircuit C hN hM).IsSolution raw := by
    rw [← strongSpernerPaperCircuitFin_eq]
    exact C.restrictedPaperRawValueFin_solution hN hM value hValue
  have hGood' : copy ∈ C.paperSelectionGood hN hM raw := by
    rw [← C.paperSelectionGoodFin_eq hN hM raw]
    exact hGood
  have hLabel := C.paperSelectionGood_label hN hM raw hRaw copy hGood' coordinate
  have hSame : C.paperSelectionLabels hN hM raw coordinate copy =
      raw (labelWire C hN hM coordinate copy) := by
    change C.repairedSorterValue raw
      (parallelSorterOldWire (C.labelStageOutputWireAt hM coordinate
        ((paperCopyEquiv N M hN hM).symm copy))) = _
    exact C.repairedSorterValue_label hM raw coordinate _
  rw [hSame] at hLabel
  change valueCode (raw (labelWire C hN hM coordinate copy)) = _
  rw [hLabel, ← C.paperSelectionCopiesFin_eq hN hM raw]
  cases (C.promisedLabel hM).label
      (unaryPoint hM (C.paperSelectionCopiesFin hN hM raw) copy) coordinate <;> rfl

/-- Total numeric hit table computed from the good bank and original
label assignment cells. Its definition also covers invalid assignments. -/
def rawSignHitWords {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (coordinate : Fin N) (sign : Bool) : List ℕ :=
  List.ofFn (fun copy : Fin (paperCopyCount N M) =>
    if copy ∈ C.paperSelectionGoodFin hN hM
      (C.restrictedPaperRawValueFin hN hM value) ∧
        labelCode C hN hM value coordinate copy = bitWord sign then 1 else 0)

@[simp] theorem rawSignHitWords_length {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (coordinate : Fin N) (sign : Bool) :
    (rawSignHitWords C hN hM value coordinate sign).length = paperCopyCount N M := by
  simp [rawSignHitWords]

/-- On valid assignments the physically produced hit table is
exactly the paper's good-copy-and-requested-sign predicate. -/
theorem rawSignHitWords_eq_semantic {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (hValue : (strongSpernerRestrictedPaperCircuitFin C hN hM).IsSolution value)
    (coordinate : Fin N) (sign : Bool) :
    rawSignHitWords C hN hM value coordinate sign =
      signHitWords (C.promisedLabel hM)
        (unaryPoint hM (C.paperSelectionCopiesFin hN hM
          (C.restrictedPaperRawValueFin hN hM value)))
        (C.paperSelectionGoodFin hN hM (C.restrictedPaperRawValueFin hN hM value))
        coordinate sign := by
  unfold rawSignHitWords signHitWords
  congr 1
  funext copy
  by_cases hGood : copy ∈ C.paperSelectionGoodFin hN hM
      (C.restrictedPaperRawValueFin hN hM value)
  · rw [labelCode_on_good C hN hM value hValue coordinate copy hGood]
    cases sign <;>
      cases (C.promisedLabel hM).label
        (unaryPoint hM (C.paperSelectionCopiesFin hN hM
          (C.restrictedPaperRawValueFin hN hM value)) copy) coordinate <;>
      simp [hGood, bitWord]
  · simp [hGood]

end StrongSpernerAnswerLabelMeaning
end FairDivision.FE.Hardness
