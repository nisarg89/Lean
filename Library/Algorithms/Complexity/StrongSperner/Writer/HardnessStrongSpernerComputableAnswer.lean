import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerComputableRestrictedSource
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerComputableRepair
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerComputableGoodCopySelection
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperSelection
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerPointWordSize
import Mathlib.Tactic

/-!
# Executable finite answer extraction from the paper source

The earlier paper-selection proof names its data through a classical
companion repair. Here the repair, numbered copies, good-copy filter,
and two-sign selection are all defined by finite computations. Their
extensional equality to the semantic data transfers the manuscript
Selection Lemma to a concrete fixed-size Boolean answer word.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Numbered unary leaf values read through the executable repair. -/
def StrongSpernerCircuit.paperSelectionCopiesFin
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue) :
    Fin (paperCopyCount N M) → Fin N → Fin M → PureValue :=
  let repaired := C.repairedSorterValueFin value
  let «prefix» := C.sorterBaseValue repaired
  let purify := freePurifyStrongSpernerBaseValue C «prefix»
  fun k i j =>
    purifyChainFamilyCopies
      (purifyChainStageWire freeUnaryRoot)
      purifyChainLeafWire purify (i, j)
      ((paperCopyEquiv N M hN hM).symm k)

/-- The finite copy reader agrees with the manuscript-indexed
copy values used in the Selection Lemma. -/
theorem StrongSpernerCircuit.paperSelectionCopiesFin_eq
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue) :
    C.paperSelectionCopiesFin hN hM value =
      C.paperSelectionCopies hN hM value := by
  funext k i j
  simp only [StrongSpernerCircuit.paperSelectionCopiesFin,
    StrongSpernerCircuit.paperSelectionCopies,
    StrongSpernerCircuit.feedbackCopies,
    StrongSpernerCircuit.feedbackPurifyValue,
    StrongSpernerCircuit.feedbackLabelValue,
    C.repairedSorterValueFin_eq]

/-- The computable good-copy set checks purity of every unary leaf. -/
def StrongSpernerCircuit.paperSelectionGoodFin
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue) :
    Finset (Fin (paperCopyCount N M)) :=
  Finset.univ.filter (fun k =>
    ∀ i : Fin N × Fin M,
      (C.paperSelectionCopiesFin hN hM value
        k i.1 i.2).IsPure)

/-- The finite purity filter is the same set as the paper's reindexed
good-copy set. -/
theorem StrongSpernerCircuit.paperSelectionGoodFin_eq
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue) :
    C.paperSelectionGoodFin hN hM value =
      C.paperSelectionGood hN hM value := by
  classical
  ext k
  rw [StrongSpernerCircuit.paperSelectionGood,
    mem_paperGoodCopySet_iff]
  simp only [StrongSpernerCircuit.paperSelectionGoodFin,
    Finset.mem_filter, Finset.mem_univ, true_and,
    StrongSpernerCircuit.feedbackGoodCopies,
    goodPurificationCopies]
  simpa only [C.paperSelectionCopiesFin_eq hN hM value,
    StrongSpernerCircuit.paperSelectionCopies] 

/-- The actual raw wire values read from a closed source solution,
using only constructive wire tags and the executable raw source. -/
def StrongSpernerCircuit.restrictedPaperRawValueFin
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (closedValue : Fin
      (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue) :
    Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue :=
  let raw := strongSpernerPaperCircuitFin C hN hM
  fun u => closedValue
    ((raw.closedWireCode raw.slotCode) (raw.oldTag u))

/-- A satisfying executable restricted circuit decodes to a
satisfying executable raw paper circuit. -/
theorem StrongSpernerCircuit.restrictedPaperRawValueFin_solution
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (closedValue : Fin
      (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (hclosed : (strongSpernerRestrictedPaperCircuitFin
      C hN hM).IsSolution closedValue) :
    (strongSpernerPaperCircuitFin C hN hM).IsSolution
      (C.restrictedPaperRawValueFin hN hM closedValue) := by
  exact (strongSpernerPaperCircuitFin C hN hM).closedCircuit_solution_decodes
      (strongSpernerPaperCircuitFin_producerWellFormed
        C hN hM) closedValue hclosed

/-- The finite good-copy selector produces the final fixed-size word
from any closed assignment, with an explicit default behavior on
invalid assignments. -/
def StrongSpernerCircuit.restrictedPaperFirstSignWordFin
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (closedValue : Fin
      (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue) : List Bool :=
  let rawValue := C.restrictedPaperRawValueFin hN hM closedValue
  let copies := C.paperSelectionCopiesFin hN hM rawValue
  let points := unaryPoint hM copies
  let good := C.paperSelectionGoodFin hN hM rawValue
  strongSpernerTwoSignAnswerBits
    ((C.promisedLabel hM).goodCopyFirstSignPoints
      (paperCopyCount_pos N M hN hM) points good)

/-- Every satisfying assignment of the concrete restricted source
yields a correct fixed-size StrongSperner answer word. -/
theorem StrongSpernerCircuit.restrictedPaperFirstSignWordFin_sound
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (closedValue : Fin
      (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (hclosed : (strongSpernerRestrictedPaperCircuitFin
      C hN hM).IsSolution closedValue) :
    (C.promisedLabel hM).IsTwoSignAnswerWord
      (C.restrictedPaperFirstSignWordFin
        hN hM closedValue) := by
  let rawValue := C.restrictedPaperRawValueFin hN hM closedValue
  have hraw : (strongSpernerPaperCircuit C hN hM).IsSolution rawValue := by
    rw [← strongSpernerPaperCircuitFin_eq]
    exact C.restrictedPaperRawValueFin_solution
      hN hM closedValue hclosed
  have hgood : (C.promisedLabel hM).GoodCopiesSolve
      (unaryPoint hM (C.paperSelectionCopiesFin
        hN hM rawValue))
      (C.paperSelectionGoodFin hN hM rawValue) := by
    simpa only [C.paperSelectionCopiesFin_eq hN hM rawValue,
      C.paperSelectionGoodFin_eq hN hM rawValue] using
      strongSpernerPaperCircuit_goodCopiesSolve
        C hN hM rawValue hraw
  exact (C.promisedLabel hM).goodCopyFirstSignAnswerWord_sound
    (paperCopyCount_pos N M hN hM)
    (unaryPoint hM (C.paperSelectionCopiesFin hN hM rawValue))
    (C.paperSelectionGoodFin hN hM rawValue) hgood

/-- The concrete answer decoder emits exactly `2N` points, so its
word has the fixed polynomial output-length bound. -/
theorem StrongSpernerCircuit.restrictedPaperFirstSignWordFin_length_le
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (closedValue : Fin
      (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue) :
    (C.restrictedPaperFirstSignWordFin
      hN hM closedValue).length ≤
      (N + N) * (N * strongSpernerCoordBitBudget M) := by
  unfold StrongSpernerCircuit.restrictedPaperFirstSignWordFin
  exact strongSpernerTwoSignAnswerBits_length_le _

end FairDivision.FE.Hardness
