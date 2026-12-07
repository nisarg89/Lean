import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerInitialAnswerRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalSourceTM2
import Mathlib.Tactic

/-!
# Uniform resources for initialized StrongSperner answer extraction

All word margins and the whole answer runtime are bounded by the same
explicit polynomial of the public source length used by the instance
writer. The assignment is explicitly present on the tape; no semantic
data are supplied through initialized memory.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerResources

open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerPaperSourceSize
open StrongSpernerInitialSourceRAM
open StrongSpernerInitialAnswerRAM
open StrongSpernerAnswerScalarSetupRAM
open StrongSpernerAnswerCoreRAM
open StrongSpernerPhysicalSourceWordBounds
open StrongSpernerPhysicalScalarRootReadyRAM
open StrongSpernerRootMapWordBounds

/-- The canonical assignment size is controlled by the already proved
raw-gate and constructive fanout count bounds. -/
theorem closedWires_le_envelope {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M) :
    (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount ≤
      8 * sourceSizeEnvelope (strongSpernerCircuitBits C).length + 2 := by
  have h := sizeBounds C hN hM
  have hFanout := (strongSpernerPaperCircuitFin C hN hM).taggedCircuit_size_le_raw_gates
    (strongSpernerPaperCircuitFin_producerWellFormed C hN hM)
  have hG : C.labelStageGates (paperPurifyGates N M) +
      (N * paperSorterSteps (paperPurifyGates N M + 1)) * 5 ≤
        sourceSizeEnvelope (strongSpernerCircuitBits C).length := by
    simpa [rawGateCount] using h.rawGates
  exact hFanout.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hG) 2)

/-- Numerical answer margins are discharged completely by the public
source word bound, including twice the closed assignment length. -/
theorem answer_word_bounds {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M) :
    let B := sourceWordBound (strongSpernerCircuitBits C).length
    ScalarPreparationWordBounds C B ∧
      (strongSpernerCircuitBits C).length + 2 < B ∧
      N * Nat.size M < B ∧ N + N < B ∧
      2 * (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount < B ∧
      C.correctedUnaryGates < B ∧
      rootMapWordBudget N M (paperPurifyGates N M) < B := by
  let P := sourceSizeEnvelope (strongSpernerCircuitBits C).length
  have h := sizeBounds C hN hM
  have hComplete := complete_word_bounds C hN hM
  have hN' : N ≤ P := by have hh := h.n; omega
  have hM' : M ≤ P := by have hh := h.m; omega
  have hSize : Nat.size M ≤ M := Lax109476Proofs.RationalSizeBounds.size_le_self M
  have hProduct : N * Nat.size M ≤ P ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hN' (hSize.trans hM')
  have hP : 100 ≤ P := h.hundred
  have hPositive : 0 < P := by omega
  have hP2 : P ≤ P ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hPositive (by decide : 1 ≤ 2)
  have hP3 : P ^ 2 ≤ P ^ 3 := Nat.pow_le_pow_right hPositive (by decide)
  have hClosed : (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount ≤
      8 * P + 2 := closedWires_le_envelope C hN hM
  have hCorr : C.correctedUnaryGates ≤ P := h.corrected
  refine ⟨hComplete.1, hComplete.2.1, ?_, ?_, ?_, ?_, hComplete.2.2.2.2.2.1⟩
  all_goals change _ < 100000 * P ^ 3 + 1; omega

/-- The complete physical answer extraction has a fixed polynomial
runtime. All N*M leaf scans, 2N first-sign scans, and point output are
included in this accounting. -/
theorem initializedAnswerCost_le_envelope {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M) :
    initializedAnswerCost C hN hM ≤
      1000000 * (sourceSizeEnvelope (strongSpernerCircuitBits C).length) ^ 4 := by
  let L := (strongSpernerCircuitBits C).length
  let P := sourceSizeEnvelope L
  let K := paperCopyCount N M
  have h := sizeBounds C hN hM
  have hP : 100 ≤ P := h.hundred
  have hN' : N ≤ P := Nat.le_of_lt (show N < P from h.n)
  have hM' : M ≤ P := Nat.le_of_lt (show M < P from h.m)
  have hK : K ≤ P := Nat.le_of_lt (show K < P from h.copies)
  have hL : L + 1 ≤ P := Nat.le_of_lt (show L + 1 < P from h.length)
  have hPositive : 0 < P := by omega
  have hP2 : P ≤ P ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hPositive (by decide : 1 ≤ 2)
  have hP3 : P ^ 2 ≤ P ^ 3 := Nat.pow_le_pow_right hPositive (by decide)
  have hP4 : P ^ 3 ≤ P ^ 4 := Nat.pow_le_pow_right hPositive (by decide)
  have hNM : N * M ≤ P ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hN' hM'
  have hNMK : (N * M) * K ≤ P ^ 3 := by simpa only [pow_succ] using Nat.mul_le_mul hNM hK
  have hNK : N * K ≤ P ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hN' hK
  have hN2 : N * N ≤ P ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hN' hN'
  have hN2M : (N * N) * M ≤ P ^ 3 := by simpa only [pow_succ] using Nat.mul_le_mul hN2 hM'
  have hRead : initialSourceReadCost C ≤ 2000 * P ^ 2 := by
    exact (initialSourceReadCost_le_inputPolynomial C).trans
      (Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left hL 2))
  have hBits : Nat.size M ≤ P :=
    (Lax109476Proofs.RationalSizeBounds.size_le_self M).trans hM'
  have hClosed : (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount ≤
      8 * P + 2 := closedWires_le_envelope C hN hM
  have hGood : (44 * (N * M) + 19) * K + 6 =
      44 * ((N * M) * K) + 19 * K + 6 := by ring
  have hWitness : (76 * K + (100 * M + 48) * N + 48) * (N + N) + 6 =
      152 * (N * K) + 200 * ((N * N) * M) + 96 * (N * N) + 96 * N + 6 := by ring
  change initialSourceReadCost C + 2 + (12 * Nat.size M + 150) +
    ((20 * (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount + 6) +
      ((44 * (N * M) + 19) * K + 6) +
      ((76 * K + (100 * M + 48) * N + 48) * (N + N) + 6)) ≤ 1000000 * P ^ 4
  rw [hGood, hWitness]
  omega

end StrongSpernerAnswerResources
end FairDivision.FE.Hardness
