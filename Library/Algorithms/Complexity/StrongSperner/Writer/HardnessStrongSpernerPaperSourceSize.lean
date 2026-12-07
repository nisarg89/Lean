import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerComputableRestrictedSource
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordSize
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSortingNetwork
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderCircuit
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Output-size budget of the paper StrongSperner source

This counts the actual corrected-label copies, sorter comparators,
fanout gates, and framed Boolean gate records. It is an output-size
bound, not yet a machine-time theorem. The polynomial is in the
numeric side length `M`; a public source-word codec must charge that
parameter accordingly.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPaperSourceSize

/-- A deliberately loose quadratic bound for the unary coordinate
decoder used by each copy. -/
theorem unaryDecoderGates_le (M : ℕ) :
    unaryDecoderGates M ≤ 10 * (M + 1) ^ 2 := by
  have hsize : Nat.size M ≤ M :=
    Nat.size_le.2 (Nat.lt_two_pow_self (n := M))
  dsimp [unaryDecoderGates,
    unaryDecoderThresholdGates,
    unaryDecoderExactGates]
  nlinarith

/-- The corrected Boolean label circuit uses the original gate table
once, plus a quadratic-in-`M` unary decoder per coordinate. -/
theorem correctedUnaryGates_le
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    C.correctedUnaryGates ≤
      N * (10 * (M + 1) ^ 2 + 4) + gates := by
  have h := Nat.mul_le_mul_left N
    (unaryDecoderGates_le M)
  simp only [StrongSpernerCircuit.correctedUnaryGates,
    StrongSpernerCircuit.unaryRawGates, Nat.mul_add]
  omega

/-- The exact raw gate count of the paper's selected-rank feedback
circuit, before the one-consumer fanout compiler. -/
def rawGateCount
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : ℕ :=
  C.labelStageGates (paperPurifyGates N M) +
    (N * paperSorterSteps
      (paperPurifyGates N M + 1)) * 5

/-- A polynomial in `N`, `M`, and the original Boolean gate count.
The cubic term charges all comparator steps in the actual sorter. -/
def rawGateBudget (N M gates : ℕ) : ℕ :=
  let K := paperCopyCount N M
  11 + (N * M) * 2 + (N * M) * K +
    (K * (N * (10 * (M + 1) ^ 2 + 4) + gates)) * 9 +
    (N * K ^ 3) * 5

/-- Every gate in the paper feedback source is included in that
explicit polynomial budget. -/
theorem rawGateCount_le_budget
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    rawGateCount C ≤ rawGateBudget N M gates := by
  let q := paperPurifyGates N M
  let K := paperCopyCount N M
  have hq : q + 1 = K := by
    simpa [q, K] using
      paperPurifyGates_add_one N M hN hM
  have hqK : q ≤ K := by omega
  have hsort : paperSorterSteps (q + 1) ≤ K ^ 3 := by
    rw [hq]
    exact paperBitonicSteps_length_le_cube K
  have hlabel := correctedUnaryGates_le C
  have hfirst : (N * M) * q ≤ (N * M) * K :=
    Nat.mul_le_mul_left _ hqK
  have hsecond :
      (q + 1) * C.correctedUnaryGates ≤
        K * (N * (10 * (M + 1) ^ 2 + 4) + gates) := by
    rw [hq]
    exact Nat.mul_le_mul_left K hlabel
  have hthird :
      (N * paperSorterSteps (q + 1)) * 5 ≤
        (N * K ^ 3) * 5 := by
    exact Nat.mul_le_mul_right 5
      (Nat.mul_le_mul_left N hsort)
  dsimp [rawGateCount, rawGateBudget,
    StrongSpernerCircuit.labelStageGates,
    q, K] at *
  omega

/-- One uniform quadratic bit budget for serializing the concrete
fanout expansion of any raw one-producer circuit. -/
theorem pureFanoutWord_length_le_square
    {w g : ℕ} (D : PureCircuit w g)
    (hD : D.ProducerWellFormed) :
    D.pureFanoutWord.length ≤ 500 * (g + 1) ^ 2 := by
  have hw : D.fanoutClosedWireCount ≤ 8 * g + 2 :=
    (D.taggedCircuit_size_le_raw_gates hD).1
  have hg : D.fanoutClosedGateCount ≤ 5 * g + 2 :=
    (D.taggedCircuit_size_le_raw_gates hD).2
  have hword := D.pureFanoutWord_length_le
  have hsizeW : Nat.size D.fanoutClosedWireCount ≤
      D.fanoutClosedWireCount :=
    Lax109476Proofs.RationalSizeBounds.size_le_self _
  have hsizeG : Nat.size D.fanoutClosedGateCount ≤
      D.fanoutClosedGateCount :=
    Lax109476Proofs.RationalSizeBounds.size_le_self _
  have hgateBudget :
      pureGateBitBudget D.fanoutClosedWireCount ≤
        5 + 6 * D.fanoutClosedWireCount := by
    dsimp [pureGateBitBudget,
      pureWireIndexBitBudget]
    omega
  have hrecord :
      D.fanoutClosedGateCount *
        pureGateBitBudget D.fanoutClosedWireCount ≤
      (5 * g + 2) * (5 + 6 * (8 * g + 2)) := by
    exact (Nat.mul_le_mul hg
      (hgateBudget.trans (by omega)))
  have hwireW :
      pureWireIndexBitBudget D.fanoutClosedWireCount ≤
        2 * D.fanoutClosedWireCount + 1 := by
    dsimp [pureWireIndexBitBudget]
    omega
  have hwireG :
      pureWireIndexBitBudget D.fanoutClosedGateCount ≤
        2 * D.fanoutClosedGateCount + 1 := by
    dsimp [pureWireIndexBitBudget]
    omega
  nlinarith

/-- The released restricted source word has polynomial output length
in the explicit paper circuit budget. -/
theorem restrictedPaperWord_length_le_budget
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    (pureCircuitBits
      (strongSpernerRestrictedPaperCircuit C hN hM)).length ≤
      500 * (rawGateBudget N M gates + 1) ^ 2 := by
  let D := strongSpernerPaperCircuit C hN hM
  have hD : D.ProducerWellFormed :=
    strongSpernerPaperCircuit_producerWellFormed C hN hM
  have hword := pureFanoutWord_length_le_square D hD
  have hraw : rawGateCount C ≤
      rawGateBudget N M gates :=
    rawGateCount_le_budget C hN hM
  have hpow : (rawGateCount C + 1) ^ 2 ≤
      (rawGateBudget N M gates + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hcount : rawGateCount C =
      C.labelStageGates (paperPurifyGates N M) +
        (N * paperSorterSteps
          (paperPurifyGates N M + 1)) * 5 := rfl
  simpa [strongSpernerRestrictedPaperCircuit,
    PureCircuit.pureFanoutWord, D,
    rawGateCount, strongSpernerPaperCircuit,
    strongSpernerFeedbackCircuit] using
    hword.trans (Nat.mul_le_mul_left 500 hpow)

/-- The size bound applies to the exact computable restricted word
that the finite source writer is required to emit. -/
theorem computableRestrictedPaperSourceBits_length_le_budget
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    (strongSpernerRestrictedPaperSourceBits
      C hN hM).length ≤
      500 * (rawGateBudget N M gates + 1) ^ 2 := by
  rw [strongSpernerRestrictedPaperSourceBits_eq_semantic]
  exact restrictedPaperWord_length_le_budget C hN hM

end StrongSpernerPaperSourceSize
end FairDivision.FE.Hardness
