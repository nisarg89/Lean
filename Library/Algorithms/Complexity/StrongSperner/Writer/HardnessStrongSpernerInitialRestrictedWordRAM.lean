import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerInitialRawWordRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPhysicalWordRAM
import ArithmeticPrograms.RAM.RAMFreshArrayExtension
import ArithmeticPrograms.RAM.RAMSuppressOutput
import Mathlib.Tactic

/-!
# Initialized public StrongSperner source to the exact restricted paper word

The original physical source producer is run with fresh fanout banks
alongside its own zero-memory banks. Intermediate raw serialization is
suppressed while retaining every computed descriptor and scalar. The
complete physical fanout producer then writes the exact restricted
paper source word. No nonzero data is preloaded in any work array.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerInitialRestrictedWordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerInitialRawWordRAM
open StrongSpernerInitialRootReadyRAM
open StrongSpernerPhysicalScalarRootReadyRAM
open StrongSpernerPhysicalArrayCapacities
open StrongSpernerRootMapWordBounds
open StrongSpernerParallelCopyWordBounds
open StrongSpernerCorrectedLabelWordBounds
open StrongSpernerThresholdDecoderBounds
open StrongSpernerGateDescriptorRAM
open StrongSpernerDescriptorCellStoreRAM
open PureCircuitFanoutClosedStoreRAM
open PureCircuitFanoutPhysicalWordRAM
open FairDivision.FE.RAMFreshArrayExtension
open FairDivision.FE.RAMSuppressOutput
open MarketTagArrayPrefix

def fanoutFreshNames : List String :=
  ["fanout.slotWire", "fanout.firstSlot", "fanout.secondSlot",
    "fanout.current", "fanout.predecessor", "closed.tag0", "closed.tag1",
    "closed.arity", "closed.first", "closed.second", "closed.third"]

def fanoutFreshCapacity {n gates : ℕ} (D : PureCircuit n gates) (a : String) : ℕ :=
  if a = "fanout.slotWire" ∨ a = "fanout.predecessor" then D.fanoutSlotCount
  else if a = "fanout.firstSlot" ∨ a = "fanout.secondSlot" then gates
  else if a = "fanout.current" then n
  else if a ∈ ["closed.tag0", "closed.tag1", "closed.arity",
      "closed.first", "closed.second", "closed.third"] then D.fanoutClosedGateCount
  else 0

def completeArrayCapacity {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (hN : 0 < N) (hM : 2 ≤ M)
    (a : String) : ℕ :=
  if a ∈ fanoutFreshNames then
    fanoutFreshCapacity (strongSpernerPaperCircuitFin C hN hM) a
  else physicalArrayCapacity C (paperPurifyGates N M) a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- All fresh fanout banks are syntactically absent from the complete
fixed raw StrongSperner source producer. -/
theorem sourceProducer_disjoint_fanout_banks :
    List.Disjoint (commandArrays initializeProducePhysicalRawWord) fanoutFreshNames := by
  have hCheck : fanoutFreshNames.any
      (fun a => (commandArrays initializeProducePhysicalRawWord).contains a) = false := by
    decide_cbv
  intro a hSource hFresh
  exact (List.any_eq_false.mp hCheck a hFresh) (List.contains_iff_mem.mpr hSource)

def copyRawCounts : Com :=
  .seq (.assign "fanout.raw.wires" (.var "source.wires"))
    (.assign "fanout.raw.gates" (.var "source.gates"))

theorem copyRawCounts_spec (B n gates : ℕ) (hn : n < B) (hg : gates < B) :
    Spec B
      (fun σ => σ.vars "source.wires" = n ∧ σ.vars "source.gates" = gates)
      copyRawCounts
      (fun σ τ => τ.vars "fanout.raw.wires" = n ∧
        τ.vars "fanout.raw.gates" = gates ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      4 := by
  intro σ ⟨hnσ, hgσ⟩
  dsimp [copyRawCounts]
  run_vcg
  all_goals simp_all

/-- A single fixed program from the physical length-prefixed public
source word to the exact restricted Pure-Circuit paper word. -/
def initializeProduceRestrictedPaperWord : Com :=
  .seq (suppressOutput initializeProducePhysicalRawWord)
    (.seq copyRawCounts produceFanoutWord)

/-- Every physical descriptor, sorting schedule, input-slot map,
fanout route, and closed gate is produced by the initialized command.
Only numerical bounded-word margins are assumptions. -/
theorem initializeProduceRestrictedPaperWord_run
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (hScalar : ScalarPreparationWordBounds C B)
    (hword : (strongSpernerCircuitBits C).length + 2 < B)
    (hDecoder : decoderPhysicalWordBudget N M < B)
    (hCorrected : correctedLabelWordBudget N M gates < B)
    (hParallel : parallelCopyWordBudget C (paperPurifyGates N M) < B)
    (hRoot : rootMapWordBudget N M (paperPurifyGates N M) < B)
    (hPadding : C.labelStageWires (paperPurifyGates N M) + 8 < B)
    (hFanoutWire : (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount < B)
    (hFanoutGate : (strongSpernerPaperCircuitFin C hN hM).fanoutClosedGateCount < B) :
    let input := (strongSpernerCircuitBits C).length ::
      bitWords (strongSpernerCircuitBits C)
    let σ := initEnv (completeArrayCapacity C hN hM) input
    ∃ τ, Run B initializeProduceRestrictedPaperWord σ τ
        ((initialRootReadyCost C + physicalRootRawCost C) + 4 +
          physicalFanoutWordCost (strongSpernerPaperCircuitFin C hN hM)) ∧
      τ.out = bitWords (strongSpernerRestrictedPaperSourceBits C hN hM) ∧
      τ.inp = [] := by
  dsimp
  let q := paperPurifyGates N M
  let input := (strongSpernerCircuitBits C).length ::
    bitWords (strongSpernerCircuitBits C)
  let original := initEnv (physicalArrayCapacity C q) input
  let complete := initEnv (completeArrayCapacity C hN hM) input
  let n := C.labelStageWires q + (N * paperSorterSteps (q + 1)) * 5
  let g := C.labelStageGates q + (N * paperSorterSteps (q + 1)) * 5
  let D : PureCircuit n g := strongSpernerPaperCircuitFin C hN hM
  let fresh := fun a => List.replicate (fanoutFreshCapacity D a) 0
  obtain ⟨τRaw, rRaw, _, hinRaw, hRawArrays, hRawWires, hRawGates, _⟩ :=
    initializeProducePhysicalRawWord_run C hN hM hScalar hword hDecoder
      hCorrected hParallel hRoot hPadding
  have hExtendedStart : extendArrays fanoutFreshNames fresh original = complete := by
    simp only [extendArrays, original, complete, initEnv, completeArrayCapacity]
    congr 1
    funext a
    split_ifs <;> rfl
  have rRawOriginal : Run B initializeProducePhysicalRawWord original τRaw
      (initialRootReadyCost C + physicalRootRawCost C) := rRaw
  have rExtended := extend_run rRawOriginal fanoutFreshNames fresh
    (fun _ ha hFresh => sourceProducer_disjoint_fanout_banks ha hFresh)
  let μ := withOutput (extendArrays fanoutFreshNames fresh τRaw) []
  have rQuietOriginal : Run B (suppressOutput initializeProducePhysicalRawWord)
      (extendArrays fanoutFreshNames fresh original) μ
      (initialRootReadyCost C + physicalRootRawCost C) := suppress_run rExtended
  have rQuiet : Run B (suppressOutput initializeProducePhysicalRawWord)
      complete μ (initialRootReadyCost C + physicalRootRawCost C) := by
    simpa only [hExtendedStart] using rQuietOriginal
  have hRawμ : GateDescriptorArrays D μ := by
    simpa [GateDescriptorArrays, μ, withOutput, extendArrays, fanoutFreshNames]
      using hRawArrays
  have hqK : q + 1 = paperCopyCount N M :=
    paperPurifyGates_add_one N M hN hM
  have hWiresμ : μ.vars "source.wires" = n := by
    simpa [μ, withOutput, extendArrays, n, hqK] using hRawWires
  have hGatesμ : μ.vars "source.gates" = g := by
    simpa [μ, withOutput, extendArrays, g, hqK] using hRawGates
  have hnB : n < B := by
    change 2 * n + 2 * D.fanoutSlotCount + 2 < B at hFanoutWire
    omega
  have hgB : g < B := by
    change g + D.fanoutSlotCount + n + 2 < B at hFanoutGate
    omega
  obtain ⟨υ, rCopy, hnυ, hgυ, hArraysυ, hinυ, houtυ⟩ :=
    (copyRawCounts_spec B n g hnB hgB) μ ⟨hWiresμ, hGatesμ⟩
  have hRawυ : GateDescriptorArrays D υ := by
    simpa [GateDescriptorArrays, hArraysυ] using hRawμ
  have hLength (a : String) (ha : a ∈ fanoutFreshNames) :
      (υ.arrs a).length = fanoutFreshCapacity D a := by
    simp [hArraysυ, μ, withOutput, extendArrays, ha, fresh]
  have hClosedEmpty : ClosedDescriptorPrefixes D.closedCircuit 0 υ := by
    intro f
    apply PrefixFilled.zero
    rw [f.table_length]
    have hf : f.closedArrayName ∈ fanoutFreshNames := by cases f <;> decide
    rw [hLength _ hf]
    cases f <;>
      simp [PureCircuitFanoutClosedStoreRAM.DescriptorField.closedArrayName, fanoutFreshCapacity]
  obtain ⟨τ, rFanout, hOutput, hinτ⟩ :=
    (produceFanoutWord_spec D
      (strongSpernerPaperCircuitFin_producerWellFormed C hN hM)
      (by have h := hScalar.wordThirteen; omega) hFanoutWire hFanoutGate)
      υ ⟨hRawυ, hnυ, hgυ,
        by simpa [fanoutFreshCapacity] using hLength "fanout.slotWire" (by decide),
        by simpa [fanoutFreshCapacity] using hLength "fanout.firstSlot" (by decide),
        by simpa [fanoutFreshCapacity] using hLength "fanout.secondSlot" (by decide),
        by simpa [fanoutFreshCapacity] using hLength "fanout.current" (by decide),
        by simpa [fanoutFreshCapacity] using hLength "fanout.predecessor" (by decide),
        hClosedEmpty⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [initializeProduceRestrictedPaperWord, Nat.add_assoc] using
      rQuiet.seq (rCopy.seq rFanout)
  · simpa [houtυ, μ, withOutput, D, PureCircuit.pureFanoutWord,
      strongSpernerRestrictedPaperSourceBits, strongSpernerRestrictedPaperCircuitFin]
      using hOutput
  · rw [hinτ, hinυ]
    simpa [μ, withOutput, extendArrays] using hinRaw

end StrongSpernerInitialRestrictedWordRAM
end FairDivision.FE.Hardness
