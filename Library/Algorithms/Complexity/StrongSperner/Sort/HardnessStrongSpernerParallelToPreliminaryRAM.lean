import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedToParallelRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperPreliminaryPhysicalRAM
import Mathlib.Tactic

/-!
# Parallel corrected Boolean bank through preliminary descriptors

The short base bank, copied corrected-label bank, and manuscript
input-wire map feed one fixed six-column preliminary descriptor
writer. This module composes the actual parallel copier with that
writer and frames the already-produced base/input data.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerParallelToPreliminaryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedToParallelRAM
open StrongSpernerCorrectedParallelBlockRAM
open StrongSpernerParallelSeparateBankRAM
open StrongSpernerPaperPreliminaryPhysicalRAM
open StrongSpernerBaseSeparateBankRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM
open StrongSpernerBoolResultSlotRAM
open StrongSpernerBoolBlockSlotsRAM

private def baseWires (N M q : ℕ) : ℕ :=
  (12 + (N * M) * 2) + (N * M) * (q * 2)
private def baseGates (N M q : ℕ) : ℕ :=
  (11 + (N * M) * 2) + (N * M) * q
private def boolGates
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) : ℕ :=
  (q + 1) * C.correctedUnaryGates

/-- First fill `parallel.*`, then copy the base bank and append the
nine-slot Boolean block into `source.*`. -/
def copyParallelAndProducePreliminary : Com :=
  .seq setupAndCopyCorrectedParallel
    producePaperPreliminaryDescriptors

/-- Read-only base descriptor and input-wire data that the parallel
copy leaves untouched. -/
def PreliminaryBaseReady
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (σ : Env) : Prop :=
  let W := baseWires N M q
  let G := baseGates N M q
  let H := boolGates C q
  let base := freePurifyCircuit N M q
  BaseDescriptorArrays base σ ∧
  σ.vars "base.gate.count" = G ∧
  DescriptorPrefixes
    (freePurifyStrongSpernerCircuit C hM q) 0 σ ∧
  σ.vars "raw.gate.count" = H ∧
  σ.vars "block.baseWires" = W ∧
  (σ.arrs "block.previousWire").length = H ∧
  σ.vars "block.zero" =
    (boolBlockWireCode W H
      (.inl (purifyChainWireCode
        (12 + (N * M) * 2) N M q
        (.inl (freeRootZero N M))))).val ∧
  σ.vars "block.one" =
    (boolBlockWireCode W H
      (.inl (purifyChainWireCode
        (12 + (N * M) * 2) N M q
        (.inl (freeRootOne N M))))).val ∧
  σ.arrs "block.inputWire" =
    List.ofFn (fun a : Fin ((q + 1) * (N * M)) =>
      (boolBlockWireCode W H
        (.inl (correctedParallelInputWire N M q a))).val) ∧
  σ.vars "block.slot.count" = 9

structure PreliminaryWordBounds
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (B q : ℕ) : Prop where
  wordNine : 9 < B
  baseGateBound :
    (11 + (N * M) * 2) + (N * M) * q < B
  inputs : (q + 1) * (N * M) < B
  boolGateBound :
    (q + 1) * C.correctedUnaryGates < B
  wholeWires :
    ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) +
      9 * ((q + 1) * C.correctedUnaryGates) +
      8 < B
  wires :
    ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) +
      ((q + 1) * C.correctedUnaryGates) * 9 < B
  gateBound :
    ((11 + (N * M) * 2) +
      (N * M) * q) +
      ((q + 1) * C.correctedUnaryGates) * 9 < B

/-- Complete preliminary descriptor bank from a typed corrected
label bank, a ready free/PURIFY base, and exact parallel capacities. -/
theorem copyParallelAndProducePreliminary_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (hCopy : ParallelCopyWordBounds C hM q B)
    (hPrelim : PreliminaryWordBounds C B q) :
    Spec B
      (fun σ =>
        StrongSpernerLabelBoolGateLoadRAM.LabelBoolGateArrays
          (C.unaryCorrectedLabelCircuit hM) σ ∧
        σ.vars "sorter.copy.limit" = q + 1 ∧
        σ.vars "paper.nm" = N * M ∧
        σ.vars "sorter.correctedGates" =
          C.correctedUnaryGates ∧
        (σ.arrs "parallel.kind").length =
          boolGates C q ∧
        (σ.arrs "parallel.arg0").length =
          boolGates C q ∧
        (σ.arrs "parallel.arg1").length =
          boolGates C q ∧
        PreliminaryBaseReady C hM q σ)
      copyParallelAndProducePreliminary
      (fun σ τ =>
        GateDescriptorArrays
          (freePurifyStrongSpernerCircuit
            C hM q) τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((6 + (((58 * C.correctedUnaryGates + 10) + 4)
        * (q + 1) + 6)) +
        ((32 * baseGates N M q + 6) +
          (((9 + 6 +
            (4 * resultSlotDecision.height + 2) +
            7 + 8) * boolGates C q + 6) +
          ((((boolBlockGateBudget + 12) * 9 + 6) +
            8) * boolGates C q + 6)))) := by
  intro σ ⟨hLabelσ, hCopiesσ,
    hNMσ, hCorrectedσ,
    hKindLengthσ, hArg0Lengthσ,
    hArg1Lengthσ, hBaseReadyσ⟩
  obtain ⟨υ, rCopy, hParallelυ,
    _, hinCopy, houtCopy⟩ :=
    (setupAndCopyCorrectedParallel_spec
      C hM q hCopy)
      σ ⟨hLabelσ, hCopiesσ,
        hNMσ, hCorrectedσ,
        hKindLengthσ, hArg0Lengthσ,
        hArg1Lengthσ⟩
  have hBaseReadyυ :
      PreliminaryBaseReady C hM q υ := by
    dsimp [PreliminaryBaseReady] at hBaseReadyσ ⊢
    rcases hBaseReadyσ with
      ⟨hBaseσ, hBaseCountσ,
        hPrefixσ, hRawCountσ,
        hWiresσ, hPreviousσ,
        hZeroσ, hOneσ,
        hInputσ, hSlotσ⟩
    have hBaseυ : BaseDescriptorArrays
        (freePurifyCircuit N M q) υ := by
      obtain ⟨h0, h1, ha, hu, hv, hw⟩ :=
        (baseDescriptorArrays_iff
          (freePurifyCircuit N M q) σ).1
          hBaseσ
      apply (baseDescriptorArrays_iff
        (freePurifyCircuit N M q) υ).2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rCopy.frame_arr "base.tag0"
          (by decide)]; exact h0
      · rw [rCopy.frame_arr "base.tag1"
          (by decide)]; exact h1
      · rw [rCopy.frame_arr "base.arity"
          (by decide)]; exact ha
      · rw [rCopy.frame_arr "base.first"
          (by decide)]; exact hu
      · rw [rCopy.frame_arr "base.second"
          (by decide)]; exact hv
      · rw [rCopy.frame_arr "base.third"
          (by decide)]; exact hw
    have hPrefixυ : DescriptorPrefixes
        (freePurifyStrongSpernerCircuit
          C hM q) 0 υ := by
      intro f
      rw [rCopy.frame_arr f.arrayName
        (by cases f <;> decide)]
      exact hPrefixσ f
    refine ⟨hBaseυ, ?_, hPrefixυ,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rCopy.frame_var "base.gate.count"
        (by decide)]; exact hBaseCountσ
    · rw [rCopy.frame_var "raw.gate.count"
        (by decide)]; exact hRawCountσ
    · rw [rCopy.frame_var "block.baseWires"
        (by decide)]; exact hWiresσ
    · rw [rCopy.frame_arr "block.previousWire"
        (by decide)]; exact hPreviousσ
    · rw [rCopy.frame_var "block.zero"
        (by decide)]; exact hZeroσ
    · rw [rCopy.frame_var "block.one"
        (by decide)]; exact hOneσ
    · rw [rCopy.frame_arr "block.inputWire"
        (by decide)]; exact hInputσ
    · rw [rCopy.frame_var "block.slot.count"
        (by decide)]; exact hSlotσ
  obtain ⟨τ, rPrelim,
    hDescriptorsτ, _, _,
    hinPrelim, houtPrelim⟩ :=
    (producePaperPreliminaryDescriptors_spec
      C hM hPrelim.wordNine
      hPrelim.baseGateBound hPrelim.inputs
      hPrelim.boolGateBound hPrelim.wholeWires
      hPrelim.wires hPrelim.gateBound)
      υ (by
        dsimp [PreliminaryBaseReady] at hBaseReadyυ
        rcases hBaseReadyυ with
          ⟨hBaseυ, hBaseCountυ,
            hPrefixυ, hRawCountυ,
            hWiresυ, hPreviousυ,
            hZeroυ, hOneυ,
            hInputυ, hSlotυ⟩
        exact ⟨hBaseυ, hParallelυ,
          hBaseCountυ, hPrefixυ,
          hRawCountυ, hWiresυ,
          hPreviousυ, hZeroυ,
          hOneυ, hInputυ, hSlotυ⟩)
  refine ⟨τ, ?_, hDescriptorsτ,
    ?_, ?_⟩
  · simpa [copyParallelAndProducePreliminary,
      baseWires, baseGates, boolGates]
      using rCopy.seq rPrelim
  · exact hinPrelim.trans hinCopy
  · exact houtPrelim.trans houtCopy

end StrongSpernerParallelToPreliminaryRAM
end FairDivision.FE.Hardness
