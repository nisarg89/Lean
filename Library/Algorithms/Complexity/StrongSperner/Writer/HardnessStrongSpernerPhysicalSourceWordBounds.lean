import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerInitialRestrictedWordRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalCapacityPolynomial
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalScalarPolynomial
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedSizeBudget
import Mathlib.Tactic

/-!
# A uniform public-input word bound for the complete source writer

The fixed initialized program no longer asks its caller to supply any
individual arithmetic margin. One explicit polynomial in the unary
public word length supplies all scalar, decoder, copy, root, fanout,
and array-address bounds. No memory contents are included in this
resource envelope.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalSourceWordBounds

open StrongSpernerInitialRestrictedWordRAM
open StrongSpernerPhysicalScalarRootReadyRAM
open StrongSpernerPhysicalCapacityPolynomial
open StrongSpernerPhysicalScalarPolynomial
open StrongSpernerPaperSourceSize
open StrongSpernerUnaryInputCodec
open StrongSpernerBitonicTaskFuel
open StrongSpernerSorterScheduleWords
open StrongSpernerRootMapWordBounds
open StrongSpernerParallelCopyWordBounds
open StrongSpernerCorrectedLabelWordBounds
open StrongSpernerThresholdDecoderBounds

/-- A polynomial whose individual summands expose the public dimensions,
copy count, decoder budget, raw circuit budget, and all work-bank capacities. -/
def sourceSizeEnvelope (L : ℕ) : ℕ :=
  100 + L + paperCopyCount L L + 10 * (L + 1) ^ 2 +
    rawGateBudget L L L + physicalBankPolynomial L L L

/-- A numerical RAM word bound; the TM simulation uses its binary size. -/
def sourceWordBound (L : ℕ) : ℕ :=
  100000 * (sourceSizeEnvelope L) ^ 3 + 1

/-- This record contains only consequences of public input length and
of the producer well-formedness already proved for the paper circuit. -/
structure SizeBounds {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (P : ℕ) : Prop where
  hundred : 100 ≤ P
  length : (strongSpernerCircuitBits C).length + 2 ≤ P
  n : N + 1 ≤ P
  m : M + 1 ≤ P
  gates : gates ≤ P
  copies : paperCopyCount N M + 1 ≤ P
  decoder : unaryDecoderGates M ≤ P
  decoderSquare : 6 * (M + 1) ^ 2 ≤ P
  corrected : C.correctedUnaryGates ≤ P
  rawGates : rawGateCount C ≤ P
  rawWires : C.labelStageWires (paperPurifyGates N M) +
    (N * paperSorterSteps (paperCopyCount N M)) * 5 ≤ 2 * P
  banks : ∀ a, StrongSpernerPhysicalArrayCapacities.physicalArrayCapacity
    C (paperPurifyGates N M) a ≤ P

/-- Every term in the resource record is bounded by the same explicit
polynomial of the actual Boolean source-word length. -/
theorem sizeBounds
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    SizeBounds C (sourceSizeEnvelope (strongSpernerCircuitBits C).length) := by
  let L := (strongSpernerCircuitBits C).length
  let P := sourceSizeEnvelope L
  let q := paperPurifyGates N M
  let K := paperCopyCount N M
  have hd := dimensions_le_word_length C
  have hNL : N ≤ L := by omega
  have hML : M ≤ L := by omega
  have hgL : gates ≤ L := by omega
  have hK : K ≤ paperCopyCount L L := by
    dsimp [K, paperCopyCount]
    gcongr
  have hD : unaryDecoderGates M ≤ 10 * (L + 1) ^ 2 :=
    (unaryDecoderGates_le M).trans (by gcongr)
  have hR : rawGateCount C ≤ rawGateBudget L L L :=
    (rawGateCount_le_budget C hN hM).trans
      (rawGateBudget_mono hNL hML hgL)
  have hqK : q + 1 = K := paperPurifyGates_add_one N M hN hM
  have hCopyCount : paperPurifyGates N M + 1 = paperCopyCount N M := hqK
  have hKpos : 0 < K := paperCopyCount_pos N M hN hM
  have hCopies : K * C.correctedUnaryGates ≤ rawGateCount C := by
    dsimp [rawGateCount, StrongSpernerCircuit.labelStageGates]
    rw [hqK]
    omega
  have hCorr : C.correctedUnaryGates ≤ rawGateCount C :=
    (Nat.le_mul_of_pos_left _ hKpos).trans hCopies
  have hProducer := strongSpernerPaperCircuitFin_producerWellFormed C hN hM
  have hWires := (strongSpernerPaperCircuitFin C hN hM).raw_wire_count_le_twice_gates hProducer
  have hWireCount : C.labelStageWires q +
      (N * paperSorterSteps K) * 5 ≤ 2 * rawGateCount C := by
    simpa only [rawGateCount, q, K, hCopyCount] using hWires
  change SizeBounds C P
  refine {
    hundred := by dsimp [P, sourceSizeEnvelope]; omega
    length := by dsimp [P, sourceSizeEnvelope]; omega
    n := by dsimp [P, sourceSizeEnvelope]; omega
    m := by dsimp [P, sourceSizeEnvelope]; omega
    gates := by dsimp [P, sourceSizeEnvelope]; omega
    copies := by change K + 1 ≤ P; dsimp only [P, sourceSizeEnvelope]; omega
    decoder := by dsimp only [P, sourceSizeEnvelope]; omega
    decoderSquare := ?_
    corrected := by dsimp only [P, sourceSizeEnvelope]; omega
    rawGates := by dsimp only [P, sourceSizeEnvelope]; omega
    rawWires := by
      change C.labelStageWires q + (N * paperSorterSteps K) * 5 ≤ 2 * P
      dsimp only [P, sourceSizeEnvelope]
      omega
    banks := ?_ }
  · have hSquare : (M + 1) ^ 2 ≤ (L + 1) ^ 2 := by gcongr
    dsimp only [P, sourceSizeEnvelope]
    omega
  · intro a
    have hb : StrongSpernerPhysicalArrayCapacities.physicalArrayCapacity C q a ≤
        physicalBankPolynomial L L L := physicalArrayCapacity_le_inputPolynomial C hN hM a
    exact hb.trans (by dsimp only [P, sourceSizeEnvelope]; omega)

set_option maxHeartbeats 1200000 in
/-- All the scalar preparation's detailed word inequalities are
consequences of a single cubic envelope. -/
theorem scalarBounds_of_sizeBounds
    {N M gates P : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (h : SizeBounds C P) :
    ScalarPreparationWordBounds C (100000 * P ^ 3 + 1) := by
  let q := paperPurifyGates N M
  let K := paperCopyCount N M
  have hqK : q + 1 = K := paperPurifyGates_add_one N M hN hM
  have hq : q ≤ P := by have hh := h.copies; omega
  have hK : K ≤ P := by have hh := h.copies; omega
  have hNp : N ≤ P := by have hh := h.n; omega
  have hMp : M ≤ P := by have hh := h.m; omega
  have hNM : N * M ≤ P ^ 2 := by
    have hh := Nat.mul_le_mul hNp hMp
    nlinarith
  have hNMq : (N * M) * q ≤ P ^ 3 := by
    have hh := Nat.mul_le_mul hNM hq
    nlinarith
  have hND : N * unaryDecoderGates M ≤ P ^ 2 := by
    have hh := Nat.mul_le_mul hNp h.decoder
    nlinarith
  have hCopies : K * C.correctedUnaryGates ≤ P ^ 2 := by
    have hh := Nat.mul_le_mul hK h.corrected
    nlinarith
  have hLevel : Nat.clog 2 K ≤ P := by
    have hh := clog_two_le_successor K
    have hKP := h.copies
    omega
  have hPower : 2 ^ Nat.clog 2 K ≤ 2 * P :=
    (power_clog_le_double K).trans (Nat.mul_le_mul_left 2 h.copies)
  have hStack : sortNodes (Nat.clog 2 K) ≤ 6 * P ^ 2 + 2 := by
    have hh := sortNodes_clog_poly K
    have hKP := h.copies
    have hp : (K + 1) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hKP 2
    omega
  have hSteps : paperSorterSteps K ≤ P ^ 3 :=
    (paperBitonicSteps_length_le_cube K).trans (by gcongr)
  have hRaw : C.labelStageGates q + (N * paperSorterSteps K) * 5 ≤ P := by
    simpa [rawGateCount, q, hqK] using h.rawGates
  have hLabelW : C.labelStageWires q ≤ 2 * P := by
    have hh : C.labelStageWires q + (N * paperSorterSteps K) * 5 ≤ 2 * P := h.rawWires
    omega
  have hLabelG : C.labelStageGates q ≤ P := by omega
  have hSortRows : N * (5 * paperSorterSteps K) ≤ P := by
    rw [show N * (5 * paperSorterSteps K) = (N * paperSorterSteps K) * 5 by ring]
    omega
  have hFiveSteps : 5 * paperSorterSteps K ≤ P := by
    have hh := Nat.le_mul_of_pos_left (5 * paperSorterSteps K) hN
    omega
  have hP : 1 ≤ P := by have hh := h.hundred; omega
  have hP2 : P ≤ P ^ 2 := by simpa only [one_mul, pow_two] using Nat.mul_le_mul_right P hP
  have hP3 : P ^ 2 ≤ P ^ 3 := by
    have hh := Nat.mul_le_mul_left (P ^ 2) hP
    simpa [pow_succ] using hh
  have hPto3 := hP2.trans hP3
  have hPos3 := hP.trans hPto3
  have hSchedule : (lowWords K).length + 1 ≤ P ^ 3 + 1 := by
    rw [(scheduleLengths K).1]
    omega
  refine {
    wordThirteen := by omega
    copies := by change K < _; omega
    decoder := by have hh := h.decoderSquare; omega
    gates := by have hh := h.gates; omega
    rawBase := by omega
    boundaryBase := by have hh := h.gates; omega
    fourN := by omega
    corrected := by have hh := h.gates; omega
    twiceM := by omega
    level := by change Nat.clog 2 K < _; omega
    power := by change 2 ^ Nat.clog 2 K < _; omega
    stack := by change sortNodes (Nat.clog 2 K) < _; omega
    schedule := by change (lowWords K).length + 1 < _; omega
    twicePurify := by change 2 * q < _; omega
    twiceUnaryInputs := by omega
    wireProduct := by
      change (N * M) * (2 * q) < _
      rw [show (N * M) * (2 * q) = 2 * ((N * M) * q) by ring]
      omega
    rootWirePrefix := by omega
    rootWires := by
      change (12 + (N * M) * 2) + (N * M) * (q * 2) < _
      rw [show (N * M) * (q * 2) = 2 * ((N * M) * q) by ring]
      omega
    gateProduct := by change (N * M) * q < _; omega
    rootGatePrefix := by omega
    rootGates := by change (11 + (N * M) * 2) + (N * M) * q < _; omega
    parallelGates := by change K * C.correctedUnaryGates < _; omega
    parallelSlots := by change 9 * (K * C.correctedUnaryGates) < _; omega
    labelWires := by change C.labelStageWires q < _; omega
    labelGates := by change C.labelStageGates q < _; omega
    fiveSteps := by change 5 * paperSorterSteps K < _; omega
    sorterRows := by change N * (5 * paperSorterSteps K) < _; omega
    finalWires := by have hh := h.rawWires; omega
    finalGates := by change C.labelStageGates q + (N * paperSorterSteps K) * 5 < _; omega }

/-- Complete word margins for the initialized restricted source command.
All premises are mathematical source dimensions; no resource premise
is left for a client of this theorem. -/
theorem complete_word_bounds
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    let B := sourceWordBound (strongSpernerCircuitBits C).length
    ScalarPreparationWordBounds C B ∧
      (strongSpernerCircuitBits C).length + 2 < B ∧
      decoderPhysicalWordBudget N M < B ∧
      correctedLabelWordBudget N M gates < B ∧
      parallelCopyWordBudget C (paperPurifyGates N M) < B ∧
      rootMapWordBudget N M (paperPurifyGates N M) < B ∧
      C.labelStageWires (paperPurifyGates N M) + 8 < B ∧
      (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount < B ∧
      (strongSpernerPaperCircuitFin C hN hM).fanoutClosedGateCount < B := by
  let P := sourceSizeEnvelope (strongSpernerCircuitBits C).length
  let K := paperCopyCount N M
  let q := paperPurifyGates N M
  have h := sizeBounds C hN hM
  have hP : 1 ≤ P := by have hh := h.hundred; omega
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hP3 : P ^ 2 ≤ P ^ 3 := by
    have hh := Nat.mul_le_mul_left (P ^ 2) hP
    simpa [pow_succ] using hh
  have hN' : N + 1 ≤ P := h.n
  have hM' : M + 1 ≤ P := h.m
  have hK : K + 1 ≤ P := h.copies
  have hg : gates ≤ P := h.gates
  have hD : unaryDecoderGates M ≤ P := h.decoder
  have hC : C.correctedUnaryGates ≤ P := h.corrected
  have hNM : N * M ≤ P ^ 2 := by
    have hh := Nat.mul_le_mul (show N ≤ P by omega) (show M ≤ P by omega)
    nlinarith
  have hqK : q + 1 = K := paperPurifyGates_add_one N M hN hM
  have hDecoder : decoderPhysicalWordBudget N M ≤ 20 * P ^ 2 := by
    unfold decoderPhysicalWordBudget
    have hh := Nat.mul_le_mul hN' (show unaryDecoderGates M + 1 ≤ 2 * P by omega)
    nlinarith
  have hCorrected : correctedLabelWordBudget N M gates ≤ 400 * P ^ 2 := by
    unfold correctedLabelWordBudget
    have hh := Nat.mul_le_mul hN'
      (show unaryDecoderGates M + M + gates + 1 ≤ 4 * P by omega)
    nlinarith
  have hParallel : parallelCopyWordBudget C q ≤ 600 * P ^ 3 := by
    unfold parallelCopyWordBudget
    have hf : q + 2 ≤ 2 * P := by omega
    have hs : N * M + C.correctedUnaryGates + 1 ≤ 3 * P ^ 2 := by nlinarith
    have hh := Nat.mul_le_mul hf hs
    nlinarith
  have hRoot : rootMapWordBudget N M q ≤ 200 * P ^ 3 := by
    unfold rootMapWordBudget
    have hf : N * M + 1 ≤ 2 * P ^ 2 := by nlinarith
    have hs : q + 1 ≤ P := by omega
    have hh := Nat.mul_le_mul hf hs
    nlinarith
  have hPadding : C.labelStageWires q + 8 ≤ 2 * P + 8 := by
    have hh : C.labelStageWires q + (N * paperSorterSteps K) * 5 ≤ 2 * P := h.rawWires
    omega
  have hRawG : C.labelStageGates q + (N * paperSorterSteps K) * 5 ≤ P := by
    simpa [rawGateCount, q, K, hqK] using h.rawGates
  have hRawGAtOriginal : C.labelStageGates q + (N * paperSorterSteps (q + 1)) * 5 ≤ P :=
    (congrArg (fun k => C.labelStageGates q + (N * paperSorterSteps k) * 5) hqK).le.trans hRawG
  have hFanout := (strongSpernerPaperCircuitFin C hN hM).taggedCircuit_size_le_raw_gates
      (strongSpernerPaperCircuitFin_producerWellFormed C hN hM)
  have hFanoutW : (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount ≤ 8 * P + 2 :=
    hFanout.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hRawGAtOriginal) 2)
  have hFanoutG : (strongSpernerPaperCircuitFin C hN hM).fanoutClosedGateCount ≤ 5 * P + 2 :=
    hFanout.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hRawGAtOriginal) 2)
  have hPto3 := hP2.trans hP3
  have hPos3 := hP.trans hPto3
  have hWord : (strongSpernerCircuitBits C).length + 2 ≤ P := h.length
  refine ⟨scalarBounds_of_sizeBounds C hN hM h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals change _ < 100000 * P ^ 3 + 1
  · omega
  · omega
  · omega
  · change parallelCopyWordBudget C q < _; omega
  · change rootMapWordBudget N M q < _; omega
  · change C.labelStageWires q + 8 < _; omega
  · omega
  · omega

/-- Uniform complete source run at its declared public-input word bound. -/
theorem initialized_restricted_source_run
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    let B := sourceWordBound (strongSpernerCircuitBits C).length
    let input := (strongSpernerCircuitBits C).length ::
      LiteralBitEmitterRAM.bitWords (strongSpernerCircuitBits C)
    ∃ τ, Lax808846Proofs.Reasoning.Run B initializeProduceRestrictedPaperWord
        (Lax808846Proofs.Imp.initEnv (completeArrayCapacity C hN hM) input) τ
        ((StrongSpernerInitialRootReadyRAM.initialRootReadyCost C +
          StrongSpernerInitialRawWordRAM.physicalRootRawCost C) + 4 +
          PureCircuitFanoutPhysicalWordRAM.physicalFanoutWordCost
            (strongSpernerPaperCircuitFin C hN hM)) ∧
      τ.out = LiteralBitEmitterRAM.bitWords
        (strongSpernerRestrictedPaperSourceBits C hN hM) ∧ τ.inp = [] := by
  rcases complete_word_bounds C hN hM with
    ⟨hScalar, hWord, hDecoder, hCorrected, hParallel,
      hRoot, hPadding, hFanoutW, hFanoutG⟩
  exact initializeProduceRestrictedPaperWord_run C hN hM hScalar hWord
    hDecoder hCorrected hParallel hRoot hPadding hFanoutW hFanoutG

end StrongSpernerPhysicalSourceWordBounds
end FairDivision.FE.Hardness
