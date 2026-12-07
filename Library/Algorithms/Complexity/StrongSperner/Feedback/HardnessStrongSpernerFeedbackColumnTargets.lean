import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerFiniteDescriptorOverwrite
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerComputableFeedback
import Mathlib.Tactic

/-!
# Target six-column arrays for the finite paper feedback circuit

The feedback pass overwrites `N*M` distinct old companion gates in
increasing flat unary-input order. These prefix arrays are the exact
physical loop invariant; at the final cursor they equal the six
columns of the computable paper circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFeedbackColumnTargets

open StrongSpernerFiniteDescriptorOverwrite
open StrongSpernerDescriptorCellStoreRAM

/-- The flat input index of each companion-producing gate. -/
def flatAddress
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (t : Fin (N * M)) :
    Fin (C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5) :=
  C.feedbackGateAddress
    (finProdFinEquiv.symm t)

/-- Its replacement NOT gate reads the selected sorted wire. -/
def flatReplacement
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (t : Fin (N * M)) :
    PureGate
      (C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5) :=
  C.feedbackReplacement hM rank
    (finProdFinEquiv.symm t)

/-- One descriptor column after the first `cursor` feedback roots. -/
def fieldPrefix
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (f : DescriptorField)
    (cursor : ℕ) : List ℕ :=
  overwriteList
    (flatAddress (q := q) C)
    (fun t => f.value
      (flatReplacement C hM rank t))
    (prefixIndices (N * M) cursor)
    (f.table
      (freePurifyStrongSpernerSorterCircuit
        C hM q))

theorem fieldPrefix_zero
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (f : DescriptorField) :
    fieldPrefix C hM rank f 0 =
      f.table
        (freePurifyStrongSpernerSorterCircuit
          C hM q) := by
  simp [fieldPrefix, prefixIndices_zero,
    overwriteList]

theorem fieldPrefix_length
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (f : DescriptorField)
    (cursor : ℕ) :
    (fieldPrefix C hM rank f
      cursor).length =
      C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5 := by
  simp [fieldPrefix,
    overwriteList_length,
    DescriptorField.table_length]

/-- One flat feedback index performs exactly one point update of
this descriptor column. -/
theorem fieldPrefix_step
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (f : DescriptorField)
    (cursor : ℕ) (hcursor : cursor < N * M) :
    fieldPrefix C hM rank f
      (cursor + 1) =
      (fieldPrefix C hM rank f
        cursor).set
        (flatAddress (q := q) C
          ⟨cursor, hcursor⟩).val
        (f.value (flatReplacement
          C hM rank ⟨cursor, hcursor⟩)) := by
  exact overwrite_prefix_step
    (flatAddress (q := q) C)
    (fun t => f.value
      (flatReplacement C hM rank t))
    (f.table
      (freePurifyStrongSpernerSorterCircuit
        C hM q)) cursor hcursor

/-- All six completed physical columns are exactly the final finite
feedback circuit. -/
theorem fieldPrefix_full
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (f : DescriptorField) :
    fieldPrefix C hM rank f
      (N * M) =
      f.table
        (strongSpernerFeedbackCircuitFin
          C hM rank) := by
  have hinj : Function.Injective
      (flatAddress (q := q) C) := by
    intro x y hxy
    apply finProdFinEquiv.symm.injective
    exact C.feedbackGateAddress_injective hxy
  unfold fieldPrefix strongSpernerFeedbackCircuitFin
  exact overwrite_prefix_full (freePurifyStrongSpernerSorterCircuit C hM q)
    (flatAddress (q := q) C) (flatReplacement C hM rank) hinj f

end StrongSpernerFeedbackColumnTargets
end FairDivision.FE.Hardness
