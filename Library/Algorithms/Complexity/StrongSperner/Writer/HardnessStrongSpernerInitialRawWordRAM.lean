import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerInitialRootReadyRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalRootToRawWordRAM
import Mathlib.Tactic

/-!
# Complete initialized physical construction of the raw paper source word

The displayed fixed command starts with zero memory and the canonical
public StrongSperner word. It reads that word, constructs all Boolean
and Pure-Circuit descriptor banks, expands the actual bitonic schedule,
captures the paper's selected wires, overwrites the feedback gates,
and writes the exact computable raw Pure-Circuit word.

The final one-consumer fanout transformation remains the next physical
stage. Numerical word margins are stated explicitly; no table producer
or source-to-circuit adapter is assumed.

This is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerInitialRawWordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerInitialRootReadyRAM
open StrongSpernerPhysicalScalarRootReadyRAM
open StrongSpernerPhysicalRootToRawWordRAM
open StrongSpernerPhysicalArrayCapacities
open StrongSpernerRootMapWordBounds
open StrongSpernerParallelCopyWordBounds
open StrongSpernerCorrectedLabelWordBounds
open StrongSpernerThresholdDecoderBounds
open StrongSpernerPaperSorterPrefixPhysicalRAM
open StrongSpernerSorterScheduleWords
open StrongSpernerSorterInputWireNumeric
open StrongSpernerGateWordWriterRAM

private def baseWires (N M q : ℕ) : ℕ :=
  (12 + (N * M) * 2) + (N * M) * (q * 2)

/-- The explicit post-readiness cost of constructing the root and map,
all preliminary and sorter descriptors, feedback, and serialized word. -/
def physicalRootRawCost
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : ℕ :=
  let q := paperPurifyGates N M
  let K := paperCopyCount N M
  let n := C.labelStageWires q + (N * paperSorterSteps K) * 5
  let G := C.labelStageGates q + (N * paperSorterSteps K) * 5
  ((16 +
    ((32 * 11 + 2) +
      ((12 + 4 + 64 + 4 + 4 + 4) * (N * M) + 6) +
      ((12 + ((53 + 8 + 4) * q + 6) + 4 + 4) * (N * M) + 6))) +
    (26 + (((35 * (N * M) + 6 + 4) + 4) * (q + 1) + 6)) + 4) +
    ((preliminaryCost C q + 2 + (32 * C.labelStageGates q + 6)) +
      (((2 + ((14 + ((21 + 4 + 4) * K + 6) +
        ((6 + 6 + 22 + ((46 + 4 + 4 + 4) * 5 + 6) + 6 + 4 + 4) *
          paperSorterSteps K + 6) +
        ((18 + 4 + 4 + 4) * M + 6) + 4 + 4) * N + 6)) +
        ((41 + 4 + 4) * (N * M) + 6) +
        ((40 * n.size + 24) + (40 * G.size + 24) +
          ((26 + gateWriterBudget n) * G + 6)))))

/-- Every operation in this command is a fixed RAM command; its
circuit-specific contents enter through the public source input. -/
def initializeProducePhysicalRawWord : Com :=
  .seq initializeProducePhysicalRootReady produceRotatedRootAndRawWord

/-- The initialized physical command produces exactly the raw paper
feedback circuit word. All sorting and descriptor tables are outputs
of its own preceding subcommands. -/
theorem initializeProducePhysicalRawWord_run
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (hScalar : ScalarPreparationWordBounds C B)
    (hword : (strongSpernerCircuitBits C).length + 2 < B)
    (hDecoder : decoderPhysicalWordBudget N M < B)
    (hCorrected : correctedLabelWordBudget N M gates < B)
    (hParallel : parallelCopyWordBudget C (paperPurifyGates N M) < B)
    (hRoot : rootMapWordBudget N M (paperPurifyGates N M) < B)
    (hPadding : C.labelStageWires (paperPurifyGates N M) + 8 < B) :
    let q := paperPurifyGates N M
    let input := (strongSpernerCircuitBits C).length ::
      bitWords (strongSpernerCircuitBits C)
    let σ := initEnv (physicalArrayCapacity C q) input
    ∃ τ, Run B initializeProducePhysicalRawWord σ τ
        (initialRootReadyCost C + physicalRootRawCost C) ∧
      τ.out = bitWords (strongSpernerRawPaperSourceBits C hN hM) ∧
      τ.inp = [] ∧
      StrongSpernerGateDescriptorRAM.GateDescriptorArrays
        (strongSpernerPaperCircuitFin C hN hM) τ ∧
      τ.vars "source.wires" = C.labelStageWires q +
        (N * paperSorterSteps (paperCopyCount N M)) * 5 ∧
      τ.vars "source.gates" = C.labelStageGates q +
        (N * paperSorterSteps (paperCopyCount N M)) * 5 ∧
      τ.vars "source.gate.count" = C.labelStageGates q +
        (N * paperSorterSteps (paperCopyCount N M)) * 5 := by
  dsimp
  let q := paperPurifyGates N M
  let K := paperCopyCount N M
  let input := (strongSpernerCircuitBits C).length ::
    bitWords (strongSpernerCircuitBits C)
  let σ := initEnv (physicalArrayCapacity C q) input
  have hqK : q + 1 = K :=
    paperPurifyGates_add_one N M hN hM
  have hCopyCount : paperPurifyGates N M + 1 = paperCopyCount N M := hqK
  have hq : 0 < q := by
    have hNM : 2 ≤ N * M := by nlinarith
    have hNMM : 4 ≤ (N * M) * M := by nlinarith
    have hKlarge : 12 ≤ K := by
      dsimp [K, paperCopyCount]
      nlinarith
    omega
  have hRootBounds := rootBankWordBounds_of_budget N M q B hRoot
  have hMapBounds := inputMapWordBounds_of_budget N M q B
    hN (by omega) hq hRoot
  have hParallelBounds := parallelCopyWordBounds_of_budget C hM q hParallel
  have hSteps : paperSorterSteps K < B := by
    have hLength := (scheduleLengths K).1
    have hSchedule := hScalar.schedule
    rw [hLength] at hSchedule
    omega
  have hWhole : baseWires N M q +
      9 * (K * C.correctedUnaryGates) + 8 < B := by
    simpa [StrongSpernerCircuit.labelStageWires,
      baseWires, q, K, hCopyCount, Nat.mul_comm] using hPadding
  have hWires : baseWires N M q +
      (K * C.correctedUnaryGates) * 9 < B := by
    simpa [StrongSpernerCircuit.labelStageWires,
      baseWires, q, K, hCopyCount] using hScalar.labelWires
  have hCoordinates : ∀ coordinate : Fin N,
      4 * coordinate.val < B ∧
      correctedOutputAddress N M gates coordinate.val < B ∧
      (5 * paperSorterSteps K) * coordinate.val < B ∧
      C.labelStageWires q +
        (5 * paperSorterSteps K) * coordinate.val < B := by
    intro coordinate
    have hc : coordinate.val < N := coordinate.isLt
    have hFour : 4 * coordinate.val < 4 * N := by omega
    have hOutput : correctedOutputAddress N M gates coordinate.val <
        N * unaryDecoderGates M + gates + 4 * N := by
      dsimp [correctedOutputAddress]
      omega
    have hShift : (5 * paperSorterSteps K) * coordinate.val ≤
        N * (5 * paperSorterSteps K) := by
      have h := Nat.mul_le_mul_left (5 * paperSorterSteps K)
        (Nat.le_of_lt hc)
      nlinarith
    have hFinal := hScalar.finalWires
    have hRows := hScalar.sorterRows
    refine ⟨hFour.trans hScalar.fourN,
      hOutput.trans hScalar.corrected, ?_, ?_⟩
    · nlinarith
    · change C.labelStageWires q + _ < B at hFinal
      nlinarith
  obtain ⟨υ, rReady, hReadyυ, hSorterυ, hEmptyυ, hinυ, houtυ⟩ :=
    initializeProducePhysicalRootReady_run C hN hM hScalar
      hword hDecoder hCorrected hParallel
  obtain ⟨τ, rRaw, houtRaw, hRawArrays, hRawWires, hRawGates, hRawCount⟩ :=
    (produceRotatedRootAndRawWord_spec C hN hM
      hRootBounds hMapBounds hScalar.wordThirteen
      hScalar.rootGates
      (by simpa [hqK] using hParallelBounds.copiedInputs)
      hScalar.parallelGates hWhole hWires hScalar.labelGates
      hMapBounds.n hMapBounds.m hMapBounds.nm hScalar.copies
      hSteps hScalar.labelWires hScalar.finalWires hScalar.finalGates
      hScalar.boundaryBase hScalar.fiveSteps hCoordinates)
      υ ⟨hReadyυ, hSorterυ, hEmptyυ⟩
  refine ⟨τ, ?_, ?_, ?_, hRawArrays, hRawWires, hRawGates, hRawCount⟩
  · simpa [initializeProducePhysicalRawWord, physicalRootRawCost,
      q, K, Nat.add_assoc] using rReady.seq rRaw
  · simpa [houtυ] using houtRaw
  · rw [rRaw.frame_inp (by decide)]
    exact hinυ

end StrongSpernerInitialRawWordRAM
end FairDivision.FE.Hardness
