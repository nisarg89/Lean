import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerComputableFeedback
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerFreePurifyNumericDescriptors
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterNetworkState
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterScheduleWords
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterComparatorNumeric
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelNumericGateArrays
import Mathlib.Tactic

/-!
# Flat addresses and six fields of the paper feedback replacement

A feedback gate replaces the first NOT of one free-root cycle. Its
address and output wire are unchanged; only its input becomes the
selected sorted wire. The physical overwrite pass can use these flat
arithmetic formulas.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFeedbackNumeric

open StrongSpernerFreePurifyNumericDescriptors
open StrongSpernerParallelNumericGateArrays
open StrongSpernerSorterNetworkState
open StrongSpernerSorterScheduleWords
open StrongSpernerSorterComparatorNumeric

/-- Flat unary input index in coordinate-major order. -/
def unaryIndex (M coordinate unary : ℕ) : ℕ :=
  M * coordinate + unary

/-- The first NOT in the free-root cycle, retained at the same gate
address through the PURIFY, Boolean-block, and sorter embeddings. -/
def feedbackGateIndex
    (M coordinate unary : ℕ) : ℕ :=
  11 + 2 * unaryIndex M coordinate unary + 1

/-- Companion output of that NOT gate. -/
def feedbackCompanionIndex
    (M coordinate unary : ℕ) : ℕ :=
  12 + 2 * unaryIndex M coordinate unary + 1

/-- Paper sample rank in the zero-based `q+1` sorter array. -/
def feedbackSampleIndex
    (N M unary : ℕ) : ℕ :=
  (unary + 1) * (2 * N * M) - 1

theorem paperFeedbackRank_numeric
    (N M : ℕ) (hN : 0 < N)
    (hM : 2 ≤ M)
    (i : Fin N × Fin M) :
    (paperFeedbackRank N M hN hM i).val =
      feedbackSampleIndex N M i.2.val := by
  simp [paperFeedbackRank,
    paperSelectedRank, sampledRank,
    feedbackSampleIndex] <;> rfl

theorem feedbackGateAddress_numeric
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N × Fin M) :
    (C.feedbackGateAddress (q := q) i).val =
      feedbackGateIndex M i.1.val
        i.2.val := by
  rcases i with ⟨coordinate, unary⟩
  change ((freeRootGateCode N M) (.inr ((coordinate, unary), true))).val = _
  rw [freeRootGateCode_cycle_numeric]
  simp only [feedbackGateIndex, unaryIndex, finProdFinEquiv_numeric, ite_true]
  omega

theorem feedbackCompanion_numeric
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N × Fin M) :
    (C.feedbackCompanion (q := q) i).val =
      feedbackCompanionIndex M i.1.val
        i.2.val := by
  rcases i with ⟨coordinate, unary⟩
  change (freeUnaryRootCompanion (coordinate, unary)).val = _
  rw [freeUnaryRootCompanion_numeric]
  simp only [feedbackCompanionIndex, unaryIndex, finProdFinEquiv_numeric]
  omega

/-- The replacement gate's physical descriptor has a fixed NOT tag;
only the selected sorted input and companion output addresses vary. -/
theorem feedbackReplacement_descriptor
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M →
      Fin (q + 1))
    (i : Fin N × Fin M) :
    typedDescriptor
      (C.feedbackReplacement hM rank i) =
      ⟨0, 0, 2,
        (C.sortedLabelWire hM i.1
          (rank i)).val,
        feedbackCompanionIndex M
          i.1.val i.2.val, 0⟩ := by
  simp [StrongSpernerCircuit.feedbackReplacement,
    typedDescriptor,
    StrongSpernerGateDescriptorRAM.tag0,
    StrongSpernerGateDescriptorRAM.tag1,
    StrongSpernerGateDescriptorRAM.arity,
    StrongSpernerGateDescriptorRAM.firstAddress,
    StrongSpernerGateDescriptorRAM.secondAddress,
    StrongSpernerGateDescriptorRAM.thirdAddress,
    feedbackCompanion_numeric C i]

/-- The selected sorted wire is precisely the current symbolic map at
the paper's sampled rank after all comparator steps. -/
theorem sortedLabelWire_finalMap
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N)
    (rank : Fin (q + 1)) :
    (C.sortedLabelWire hM coordinate rank).val =
      (wireStateAt
        (paperBitonicSteps (q + 1)) 0
        (parallelSorterBefore
          (C.labelStageOutputWireAt hM)
          coordinate)
        (parallelSorterOutputWire
          (C.labelStageWires_pos q)
          coordinate)
        (paperSorterSteps (q + 1))
        rank).val := by
  unfold StrongSpernerCircuit.sortedLabelWire
    parallelSorterFinalWire
  rw [← wireStateAt_final]
  rfl

end StrongSpernerFeedbackNumeric
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness
namespace StrongSpernerFeedbackNumeric

/-- Ordered selected sorter-wire addresses, one per original unary
input, in coordinate-major order. -/
def selectedWireWords
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1)) :
    List ℕ :=
  List.ofFn fun t : Fin (N * M) =>
    (C.sortedLabelWire hM
      (finProdFinEquiv.symm t).1
      (rank (finProdFinEquiv.symm t))).val

theorem selectedWireWords_length
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1)) :
    (selectedWireWords C hM rank).length =
      N * M := by
  simp [selectedWireWords]

theorem selectedWireWords_at
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (i : Fin N × Fin M) :
    (selectedWireWords C hM rank)[(finProdFinEquiv i).val]'(by
      rw [selectedWireWords_length]
      exact (finProdFinEquiv i).isLt) =
      (C.sortedLabelWire hM i.1
        (rank i)).val := by
  simp only [selectedWireWords, List.getElem_ofFn]
  change (C.sortedLabelWire hM (finProdFinEquiv.symm (finProdFinEquiv i)).1
    (rank (finProdFinEquiv.symm (finProdFinEquiv i)))).val = _
  rw [Equiv.symm_apply_apply]

theorem selectedWireWords_bounded
    {N M gates q B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1))
    (hWires :
      C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5 < B) :
    ∀ v ∈ selectedWireWords C hM rank,
      v < B := by
  intro v hv
  obtain ⟨t, rfl⟩ :=
    List.mem_ofFn.mp hv
  exact (C.sortedLabelWire hM
    (finProdFinEquiv.symm t).1
    (rank (finProdFinEquiv.symm t))).isLt.trans hWires

end StrongSpernerFeedbackNumeric
end FairDivision.FE.Hardness
