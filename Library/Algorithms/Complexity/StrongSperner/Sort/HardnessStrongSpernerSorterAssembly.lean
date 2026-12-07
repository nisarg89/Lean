import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitParallelSorterMeaning
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerConcreteLabelAssembly

/-!
# All manuscript sorters after the concrete label circuit

Each coordinate receives the same fixed bitonic network, fed by its
`q+1` purified label outputs. The actual finite array appends all of
the five-gate comparator blocks and names every final sorted wire.
This preliminary array still has the old free-root cycle; the final
feedback module replaces one cycle gate per unary root.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Raw label-stage wire count. -/
def StrongSpernerCircuit.labelStageWires
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) : ℕ :=
  ((12 + (N * M) * 2) + (N * M) * (q * 2)) +
    ((q + 1) * C.correctedUnaryGates) * 9

/-- Raw label-stage gate count. -/
def StrongSpernerCircuit.labelStageGates
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) : ℕ :=
  ((11 + (N * M) * 2) + (N * M) * q) +
    ((q + 1) * C.correctedUnaryGates) * 9

/-- There is always at least one old wire, including the constant
gadget, for the total sorter output lookup. -/
theorem StrongSpernerCircuit.labelStageWires_pos
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) : 0 < C.labelStageWires q := by
  unfold StrongSpernerCircuit.labelStageWires
  omega

/-- A version with the side-length proof explicit, used by the actual
finite source reduction. -/
def StrongSpernerCircuit.labelStageOutputWireAt
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N) (copy : Fin (q + 1)) :
    Fin (C.labelStageWires q) :=
  let P := parallelBoolCircuit (q + 1)
    (C.unaryCorrectedLabelCircuit hM)
  boolBlockGateWire P
    (P.output (finProdFinEquiv (copy, coordinate)))

/-- The preliminary circuit containing every label copy and all
coordinate-wise robust sorters. -/
def freePurifyStrongSpernerSorterCircuit
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ) :
    PureCircuit
      (C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5)
      (C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5) :=
  parallelSorterRawCircuit
    (C.labelStageWires_pos q)
    (freePurifyStrongSpernerCircuit C hM q)
    (C.labelStageOutputWireAt hM)

/-- The actual wire holding sorted rank `rank` in coordinate `i`. -/
def StrongSpernerCircuit.sortedLabelWire
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N) (rank : Fin (q + 1)) :
    Fin
      (C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5) :=
  parallelSorterFinalWire
    (C.labelStageWires_pos q)
    (C.labelStageOutputWireAt hM)
    coordinate rank

/-- The old label-stage assignment extracted from any satisfying
preliminary sorter assignment. -/
def StrongSpernerCircuit.sorterBaseValue
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin
      (C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5) → PureValue) :
    Fin (C.labelStageWires q) → PureValue :=
  fun w => value (parallelSorterOldWire w)

/-- The preliminary sorter stage preserves the full corrected-label
source solution on its old wires. -/
theorem freePurifyStrongSpernerSorter_base_solution
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (value : Fin
      (C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (freePurifyStrongSpernerSorterCircuit
      C hM q).IsSolution value) :
    (freePurifyStrongSpernerCircuit C hM q).IsSolution
      (C.sorterBaseValue value) := by
  exact parallelSorterRawCircuit_base_solution
    (C.labelStageWires_pos q)
    (freePurifyStrongSpernerCircuit C hM q)
    (C.labelStageOutputWireAt hM) value hvalue

/-- Every preliminary sorter has the exact robust sorting premise
needed by the manuscript selection proof. -/
theorem freePurifyStrongSpernerSorter_sorted
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (value : Fin
      (C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5) → PureValue)
    (hvalue : (freePurifyStrongSpernerSorterCircuit
      C hM q).IsSolution value)
    (coordinate : Fin N) :
    (∀ rank : Fin (q + 1),
      rank.val <
        (Finset.univ.filter (fun copy : Fin (q + 1) =>
          value (parallelSorterOldWire
            (C.labelStageOutputWireAt hM coordinate copy)) =
              .zero)).card →
      value (C.sortedLabelWire hM coordinate rank) = .zero) ∧
    (∀ rank : Fin (q + 1),
      (q + 1) -
        (Finset.univ.filter (fun copy : Fin (q + 1) =>
          value (parallelSorterOldWire
            (C.labelStageOutputWireAt hM coordinate copy)) =
              .one)).card ≤ rank.val →
      value (C.sortedLabelWire hM coordinate rank) = .one) := by
  exact parallelSorterRawCircuit_sorted
    (C.labelStageWires_pos q)
    (freePurifyStrongSpernerCircuit C hM q)
    (C.labelStageOutputWireAt hM)
    value hvalue coordinate

end FairDivision.FE.Hardness
