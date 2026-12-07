import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerInitialCorrectedLabelRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalScalarRootReadyRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelCopyWordBounds
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerRotatedReadySorterFrameRAM
import Mathlib.Tactic

/-!
# Public source from zero memory to physical root/raw-word readiness

One fixed command now reads the canonical public source, constructs
all decoder and corrected-label tables, computes and writes the actual
bitonic schedule, computes all scalar counts, and fills every parallel
corrected-label copy.  Its postcondition is the exact input to the
already written physical root/map/sorter/feedback/raw-word producer.

This is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerInitialRootReadyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerInitialSourceRAM
open StrongSpernerInitialCorrectedLabelRAM
open StrongSpernerPhysicalArrayCapacities
open StrongSpernerPhysicalScalarPipelineRAM
open StrongSpernerPhysicalScalarRootReadyRAM
open StrongSpernerParallelRootReadyRAM
open StrongSpernerCorrectedToParallelRAM
open StrongSpernerParallelCopyWordBounds
open StrongSpernerRotatedReadyPipelineRAM
open StrongSpernerPreparedRawWordRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerThresholdDecoderBounds
open StrongSpernerCorrectedLabelWordBounds

/-- No source dimensions or circuit tables are embedded in the
program text; every loop reads its counts from physical registers. -/
def initializeProducePhysicalRootReady : Com :=
  .seq initializeReadAndProduceCorrectedLabel
    (.seq preparePaperScalars setupAndCopyCorrectedParallel)

def initialRootReadyCost
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : ℕ :=
  initialSourceReadCost C + decoderAndCorrectedLabelCost N M gates +
    scalarSetupCost N M +
      (6 + (((58 * C.correctedUnaryGates + 10) + 4) *
        (paperPurifyGates N M + 1) + 6))

/-- Exact initialized handoff to the physical root/raw word writer.
Only numerical margins are assumptions; every bank value and the
sorting schedule is produced by the displayed fixed command. -/
theorem initializeProducePhysicalRootReady_run
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (hScalar : ScalarPreparationWordBounds C B)
    (hword : (strongSpernerCircuitBits C).length + 2 < B)
    (hDecoder : decoderPhysicalWordBudget N M < B)
    (hCorrected : correctedLabelWordBudget N M gates < B)
    (hParallel : parallelCopyWordBudget C (paperPurifyGates N M) < B) :
    let q := paperPurifyGates N M
    let input := (strongSpernerCircuitBits C).length ::
      bitWords (strongSpernerCircuitBits C)
    let σ := initEnv (physicalArrayCapacity C q) input
    ∃ τ, Run B initializeProducePhysicalRootReady σ τ
        (initialRootReadyCost C) ∧
      RotatedBaseInputReady C hM q τ ∧
      SorterPrepared C hN hM q τ ∧
      DescriptorPrefixes
        (freePurifyStrongSpernerSorterCircuit C hM q) 0 τ ∧
      τ.inp = [] ∧ τ.out = [] := by
  dsimp
  let q := paperPurifyGates N M
  let input := (strongSpernerCircuitBits C).length ::
    bitWords (strongSpernerCircuitBits C)
  let σ := initEnv (physicalArrayCapacity C q) input
  obtain ⟨υ, rLabels, hLabelυ, _, hNυ, hMυ, hGυ,
    hinυ, houtυ, hLengthsυ⟩ :=
    initializeReadAndProduceCorrectedLabel_run C hN hM
      (by have h := hScalar.wordThirteen; omega)
      hword hScalar.copies hScalar.decoder hDecoder hCorrected
  obtain ⟨θ, rScalars, hUncopiedθ, hSorterθ⟩ :=
    preparePaperScalars_rootReady_run C hN hM hScalar υ
      hNυ hMυ hGυ hLabelυ hLengthsυ
  obtain ⟨τ, rParallel, hReadyτ, hSorterτ, hinParallel, houtParallel⟩ :=
    (copyCorrectedParallel_rootReady_spec C hN hM q
      (parallelCopyWordBounds_of_budget C hM q hParallel))
      θ ⟨hUncopiedθ, hSorterθ⟩
  have rAll : Run B initializeProducePhysicalRootReady σ τ
      (initialRootReadyCost C) := by
    simpa [initializeProducePhysicalRootReady,
      initialRootReadyCost, q, Nat.add_assoc] using
      rLabels.seq (rScalars.seq rParallel)
  have hEmptyσ := initial_sorter_descriptor_prefix C hM q input
  have hEmptyτ : DescriptorPrefixes
      (freePurifyStrongSpernerSorterCircuit C hM q) 0 τ := by
    intro field
    change MarketTagArrayPrefix.PrefixFilled
      (field.table (freePurifyStrongSpernerSorterCircuit C hM q))
      (τ.arrs field.arrayName) 0
    rw [rAll.frame_arr field.arrayName (by cases field <;> decide)]
    exact hEmptyσ field
  refine ⟨τ, rAll, hReadyτ, hSorterτ, hEmptyτ, ?_, ?_⟩
  · rw [hinParallel, rScalars.frame_inp (by decide)]
    exact hinυ
  · rw [houtParallel, rScalars.out_eq (by decide)]
    exact houtυ

end StrongSpernerInitialRootReadyRAM
end FairDivision.FE.Hardness
