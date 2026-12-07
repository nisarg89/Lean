import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperSelection
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordFanoutReduction
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerWordRelation

/-!
# Restricted Pure-Circuit source of the paper's StrongSperner instance

The raw finite circuit with selected-rank feedback has one producer per
wire. The common fanout compiler turns it into the required restricted
one-producer/one-consumer Pure-Circuit source. Every solution of that
restricted circuit decodes to a raw solution, and the manuscript's
good-copy selection yields a fixed-size StrongSperner answer word.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The actual restricted source circuit emitted by the paper-specific
StrongSperner reduction. -/
noncomputable def strongSpernerRestrictedPaperCircuit
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :=
  (strongSpernerPaperCircuit C hN hM).closedCircuit

/-- Its finite gate array has exactly one producer and one consumer
for every wire, as required by the restricted source relation. -/
theorem strongSpernerRestrictedPaperCircuit_wellFormed
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    (strongSpernerRestrictedPaperCircuit C hN hM).WellFormed := by
  exact (strongSpernerPaperCircuit C hN hM).closedCircuit_wellFormed
      (strongSpernerPaperCircuit_producerWellFormed C hN hM)

/-- Old raw source-wire values recovered from a satisfying restricted
source assignment. -/
noncomputable def StrongSpernerCircuit.restrictedPaperRawValue
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (closedValue : Fin
      (strongSpernerPaperCircuit C hN hM).fanoutClosedWireCount → PureValue) :
    Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps
        (paperPurifyGates N M + 1)) * 5) → PureValue :=
  let raw := strongSpernerPaperCircuit C hN hM
  fun u => closedValue
    ((raw.closedWireCode raw.slotCode) (raw.oldTag u))

/-- Every restricted solution decodes to a satisfying assignment of
the actual raw label-sorter-feedback circuit. -/
theorem StrongSpernerCircuit.restrictedPaperRawValue_solution
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (closedValue : Fin
      (strongSpernerPaperCircuit C hN hM).fanoutClosedWireCount → PureValue)
    (hclosed : (strongSpernerRestrictedPaperCircuit
      C hN hM).IsSolution closedValue) :
    (strongSpernerPaperCircuit C hN hM).IsSolution
        (C.restrictedPaperRawValue hN hM closedValue) := by
  exact (strongSpernerPaperCircuit C hN hM).closedCircuit_solution_decodes
      (strongSpernerPaperCircuit_producerWellFormed C hN hM)
      closedValue hclosed

/-- The restricted source solution induces a good-copy cluster and
both label signs in every coordinate. -/
theorem StrongSpernerCircuit.restrictedPaperGoodCopiesSolve
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (closedValue : Fin
      (strongSpernerPaperCircuit C hN hM).fanoutClosedWireCount → PureValue)
    (hclosed : (strongSpernerRestrictedPaperCircuit
      C hN hM).IsSolution closedValue) :
    (C.promisedLabel hM).GoodCopiesSolve
      (unaryPoint hM
        (C.paperSelectionCopies hN hM
          (C.restrictedPaperRawValue hN hM closedValue)))
      (C.paperSelectionGood hN hM
        (C.restrictedPaperRawValue hN hM closedValue)) := by
  exact strongSpernerPaperCircuit_goodCopiesSolve
    C hN hM (C.restrictedPaperRawValue hN hM closedValue)
    (C.restrictedPaperRawValue_solution hN hM
      closedValue hclosed)

/-- Canonical fixed-size StrongSperner answer word extracted from the
restricted circuit's good copies. -/
noncomputable def StrongSpernerCircuit.restrictedPaperAnswerWord
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (closedValue : Fin
      (strongSpernerPaperCircuit C hN hM).fanoutClosedWireCount → PureValue) : List Bool := by
  classical
  let rawValue := C.restrictedPaperRawValue hN hM closedValue
  let points := unaryPoint hM
    (C.paperSelectionCopies hN hM rawValue)
  let good := C.paperSelectionGood hN hM rawValue
  exact if h : (C.promisedLabel hM).GoodCopiesSolve points good then
    strongSpernerTwoSignAnswerBits
      (fun j => points
        ((C.promisedLabel hM).goodCopyTwoSignIndex
          points good h j))
  else []

/-- On every restricted source solution, the extracted word is a
correct fixed-size answer to the promised StrongSperner instance. -/
theorem StrongSpernerCircuit.restrictedPaperAnswerWord_sound
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (closedValue : Fin
      (strongSpernerPaperCircuit C hN hM).fanoutClosedWireCount → PureValue)
    (hclosed : (strongSpernerRestrictedPaperCircuit
      C hN hM).IsSolution closedValue) :
    (C.promisedLabel hM).IsTwoSignAnswerWord
      (C.restrictedPaperAnswerWord hN hM closedValue) := by
  classical
  let rawValue := C.restrictedPaperRawValue hN hM closedValue
  let points := unaryPoint hM
    (C.paperSelectionCopies hN hM rawValue)
  let good := C.paperSelectionGood hN hM rawValue
  have hgood : (C.promisedLabel hM).GoodCopiesSolve
      points good :=
    C.restrictedPaperGoodCopiesSolve hN hM closedValue hclosed
  change (C.promisedLabel hM).IsTwoSignAnswerWord
    (if h : (C.promisedLabel hM).GoodCopiesSolve points good then
      strongSpernerTwoSignAnswerBits
        (fun j => points ((C.promisedLabel hM).goodCopyTwoSignIndex points good h j))
    else [])
  rw [dite_eq_left hgood]
  exact (C.promisedLabel hM).twoSignAnswerWord_of_goodCopies
    points good hgood

end FairDivision.FE.Hardness
