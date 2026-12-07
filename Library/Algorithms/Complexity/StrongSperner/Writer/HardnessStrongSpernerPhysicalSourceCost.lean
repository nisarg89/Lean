import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalSourceWordBounds
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalLabelPolynomial
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalScalarPolynomial
import Mathlib.Tactic

/-!
# Polynomial cost of the entire initialized StrongSperner source

The bound includes reading the public word, constructing every Boolean
and Pure-Circuit bank, generating the sorting schedule, inserting the
selected-rank feedback, constructing all fanout routes and descriptors,
and writing the exact restricted circuit word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalSourceCost

open StrongSpernerPhysicalSourceWordBounds
open StrongSpernerInitialRestrictedWordRAM
open StrongSpernerInitialRootReadyRAM
open StrongSpernerInitialRawWordRAM
open StrongSpernerInitialSourceRAM
open StrongSpernerInitialCorrectedLabelRAM
open StrongSpernerPhysicalScalarPipelineRAM
open StrongSpernerPhysicalScalarPolynomial
open StrongSpernerPhysicalLabelPolynomial
open StrongSpernerPaperSorterPrefixPhysicalRAM
open StrongSpernerBoolResultSlotRAM
open StrongSpernerBoolBlockSlotsRAM
open StrongSpernerGateWordWriterRAM
open StrongSpernerPaperSourceSize
open StrongSpernerUnaryInputCodec
open PureCircuitFanoutPhysicalWordRAM

/-- The constant records the fixed Boolean block dispatcher sizes.
These are properties of one command, independent of the public input. -/
def sourceTimeCoefficient : ℕ :=
  10000000 + 1000 * resultSlotDecision.height + 1000 * boolBlockGateBudget

def initializedSourceCost {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M) : ℕ :=
  (initialRootReadyCost C + physicalRootRawCost C) + 4 +
    physicalFanoutWordCost (strongSpernerPaperCircuitFin C hN hM)

/-- The preliminary Boolean-to-Pure-Circuit block construction is
linear in its actual descriptor counts, including all six stores. -/
theorem preliminaryCost_le_sizeEnvelope
    {N M gates P : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (h : SizeBounds C P) :
    preliminaryCost C (paperPurifyGates N M) ≤
      (1000 + 4 * resultSlotDecision.height + 9 * boolBlockGateBudget) * P := by
  let q := paperPurifyGates N M
  let K := paperCopyCount N M
  have hqK : q + 1 = K := paperPurifyGates_add_one N M hN hM
  have hRaw : C.labelStageGates q + (N * paperSorterSteps K) * 5 ≤ P := by
    simpa [rawGateCount, q, K, hqK] using h.rawGates
  have hBase : (11 + (N * M) * 2) + (N * M) * q ≤ P := by
    dsimp [StrongSpernerCircuit.labelStageGates] at hRaw
    omega
  have hBool : (q + 1) * C.correctedUnaryGates ≤ P := by
    dsimp [StrongSpernerCircuit.labelStageGates] at hRaw
    omega
  have hh := Nat.mul_le_mul_left
    (154 + 4 * resultSlotDecision.height + 9 * boolBlockGateBudget) hBool
  have hP := h.hundred
  dsimp [preliminaryCost]
  change 32 * ((11 + (N * M) * 2) + (N * M) * q) + 6 +
    (((9 + 6 + (4 * resultSlotDecision.height + 2) + 7 + 8) *
      ((q + 1) * C.correctedUnaryGates) + 6) +
      (((((boolBlockGateBudget + 12) * 9 + 6) + 8) *
        ((q + 1) * C.correctedUnaryGates)) + 6)) ≤ _
  nlinarith

/-- The physical root, preliminary tables, sorter, feedback, and raw
serialization have quartic cost in the shared size envelope. -/
theorem physicalRootRawCost_le_sizeEnvelope
    {N M gates P : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (h : SizeBounds C P) :
    physicalRootRawCost C ≤
      (1000000 + 1000 * resultSlotDecision.height +
        1000 * boolBlockGateBudget) * P ^ 4 := by
  let q := paperPurifyGates N M
  let K := paperCopyCount N M
  let n := C.labelStageWires q + (N * paperSorterSteps K) * 5
  let G := C.labelStageGates q + (N * paperSorterSteps K) * 5
  have hqK : q + 1 = K := paperPurifyGates_add_one N M hN hM
  have hP : 100 ≤ P := h.hundred
  have hN' : N ≤ P := by have hh := h.n; omega
  have hM' : M ≤ P := by have hh := h.m; omega
  have hK : K ≤ P := by have hh := h.copies; omega
  have hq : q ≤ P := by omega
  have hn : n ≤ 2 * P := h.rawWires
  have hG : G ≤ P := by simpa [G, rawGateCount, q, K, hqK] using h.rawGates
  have hLabelG : C.labelStageGates q ≤ P := by dsimp [G] at hG; omega
  have hNM : N * M ≤ P ^ 2 := by
    have hh := Nat.mul_le_mul hN' hM'
    nlinarith
  have hNMq : (N * M) * q ≤ P ^ 3 := by
    have hh := Nat.mul_le_mul hNM hq
    nlinarith
  have hNMK : (N * M) * K ≤ P ^ 3 := by
    have hh := Nat.mul_le_mul hNM hK
    nlinarith
  have hStep : paperSorterSteps K ≤ P ^ 3 :=
    (paperBitonicSteps_length_le_cube K).trans (by gcongr)
  have hNStep : N * paperSorterSteps K ≤ P ^ 4 := by
    have hh := Nat.mul_le_mul hN' hStep
    nlinarith
  have hNK : N * K ≤ P ^ 2 := by
    have hh := Nat.mul_le_mul hN' hK
    nlinarith
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hP3 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hP4 : P ^ 3 ≤ P ^ 4 := by nlinarith
  have hSizeN : n.size ≤ 2 * P :=
    (Lax109476Proofs.RationalSizeBounds.size_le_self n).trans hn
  have hSizeG : G.size ≤ P :=
    (Lax109476Proofs.RationalSizeBounds.size_le_self G).trans hG
  have hSerialize : (26 + gateWriterBudget n) * G ≤
      (126 + 320 * P) * P := by
    unfold gateWriterBudget
    exact Nat.mul_le_mul (by omega) hG
  have hPrelim := preliminaryCost_le_sizeEnvelope C hN hM h
  have hPrelimP :
      (1000 + 4 * resultSlotDecision.height + 9 * boolBlockGateBudget) * P ≤
      (1000 + 4 * resultSlotDecision.height + 9 * boolBlockGateBudget) * P ^ 4 :=
    Nat.mul_le_mul_left _ (hP2.trans (hP3.trans hP4))
  unfold physicalRootRawCost
  change ((16 + ((32 * 11 + 2) +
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
          ((26 + gateWriterBudget n) * G + 6))))) ≤ _
  rw [hqK]
  nlinarith

/-- Exact public-source construction time, including fanout closure,
is polynomial in the same size envelope used for the word bound. -/
theorem initializedSourceCost_le_sizeEnvelope
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    initializedSourceCost C hN hM ≤ sourceTimeCoefficient *
      (sourceSizeEnvelope (strongSpernerCircuitBits C).length) ^ 4 := by
  let L := (strongSpernerCircuitBits C).length
  let P := sourceSizeEnvelope L
  let q := paperPurifyGates N M
  let K := paperCopyCount N M
  have h : SizeBounds C P := sizeBounds C hN hM
  have hP : 100 ≤ P := h.hundred
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hP3 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hP4 : P ^ 3 ≤ P ^ 4 := by nlinarith
  have hL : L + 1 ≤ P := by
    have hh : L + 2 ≤ P := h.length
    omega
  have hDimensions : N + M + gates + 3 ≤ L := dimensions_le_word_length C
  have hSum : N + M + gates + 2 ≤ P := by omega
  have hK : K ≤ P := by
    have hh : K + 1 ≤ P := h.copies
    omega
  have hM' : M + 1 ≤ P := h.m
  have hqK : q + 1 = K := paperPurifyGates_add_one N M hN hM
  have hRead : initialSourceReadCost C ≤ 2000 * P ^ 2 := by
    have hh := initialSourceReadCost_le_inputPolynomial C
    exact hh.trans (by gcongr)
  have hLabel : decoderAndCorrectedLabelCost N M gates ≤ 100000 * P ^ 3 :=
    (decoderAndCorrectedLabelCost_le_cubic N M gates).trans (by gcongr)
  have hScalar : scalarSetupCost N M ≤ 270000 * P ^ 3 := by
    have hh := scalarSetupCost_le_parameterPolynomial N M
    have hArg : paperCopyCount N M + M + 2 ≤ 3 * P := by omega
    have hp := Nat.pow_le_pow_left hArg 3
    dsimp [scalarParameterPolynomial] at hh
    nlinarith
  have hCopyProduct : C.correctedUnaryGates * K ≤ P ^ 2 := by
    have hh := Nat.mul_le_mul h.corrected hK
    nlinarith
  have hCopy : 6 + (((58 * C.correctedUnaryGates + 10) + 4) *
      (q + 1) + 6) ≤ 100 * P ^ 2 := by
    rw [hqK]
    nlinarith
  have hRaw := physicalRootRawCost_le_sizeEnvelope C hN hM h
  have hFanout := physicalFanoutWordCost_le_raw_square
    (strongSpernerPaperCircuitFin C hN hM)
    (strongSpernerPaperCircuitFin_producerWellFormed C hN hM)
  have hRawCount : C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5 ≤ P := by
    simpa [rawGateCount, q] using h.rawGates
  have hFanout' : physicalFanoutWordCost (strongSpernerPaperCircuitFin C hN hM) ≤
      84000 * P ^ 2 := by
    have hArg : C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5 + 1 ≤ 2 * P := by omega
    have hp := Nat.pow_le_pow_left hArg 2
    change _ ≤ 21000 * (C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5 + 1) ^ 2 at hFanout
    nlinarith
  dsimp [initializedSourceCost, initialRootReadyCost, sourceTimeCoefficient]
  change initialSourceReadCost C + decoderAndCorrectedLabelCost N M gates +
      scalarSetupCost N M + (6 + (((58 * C.correctedUnaryGates + 10) + 4) *
        (q + 1) + 6)) + physicalRootRawCost C + 4 +
      physicalFanoutWordCost (strongSpernerPaperCircuitFin C hN hM) ≤ _
  nlinarith

end StrongSpernerPhysicalSourceCost
end FairDivision.FE.Hardness
