import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicTaskFuel
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorRepresentationCore
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterAssembly
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterScheduleWords
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawOutputRepresentationCore
import Mathlib.Tactic

/-!
# Input-dependent lengths of all physical StrongSperner banks

The imported IMP+-to-TM transfer theorem permits an array-length
function chosen for each input word. The array lengths below come from
the decoded unary dimensions and gate count. No data is preloaded:
`initEnv` fills every array with zero, and the fixed source command
must still produce all descriptor and schedule values.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalArrayCapacities

open Lax808846Proofs.Imp
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerRawGateArraysRAM
open StrongSpernerRawOutputRAM
open MarketTagArrayPrefix

private def rawNames : List String :=
  ["raw.kind", "raw.arg0", "raw.arg1"]
private def decoderNames : List String :=
  ["decoder.kind", "decoder.arg0",
    "decoder.arg1"]
private def labelNames : List String :=
  ["label.kind", "label.arg0", "label.arg1"]
private def thresholdNames : List String :=
  ["threshold.kind", "threshold.arg0",
    "threshold.arg1"]
private def parallelNames : List String :=
  ["parallel.kind", "parallel.arg0",
    "parallel.arg1"]
private def rootNames : List String :=
  ["root.tag0", "root.tag1", "root.arity",
    "root.first", "root.second", "root.third"]
private def baseNames : List String :=
  ["base.tag0", "base.tag1", "base.arity",
    "base.first", "base.second", "base.third"]
private def finalNames : List String :=
  ["source.tag0", "source.tag1", "source.arity",
    "source.first", "source.second", "source.third"]
private def scheduleStackNames : List String :=
  ["schedule.stack.tag", "schedule.stack.level",
    "schedule.stack.offset"]

/-- Static capacities for all arrays in the one fixed physical paper
source command. The six final columns have the sorter circuit's gate
count; the two shorter banks have their own exact counts. -/
def physicalArrayCapacity
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (a : String) : ℕ :=
  if a ∈ rawNames then gates
  else if a = "raw.output" then N
  else if a ∈ decoderNames then
    unaryDecoderGates M
  else if a ∈ labelNames then
    C.correctedUnaryGates
  else if a ∈ thresholdNames then
    unaryDecoderThresholdGates M
  else if a = "unary.decoderOutput" then
    N * Nat.size M
  else if a ∈ parallelNames then
    (q + 1) * C.correctedUnaryGates
  else if a ∈ rootNames then
    ((11 + (N * M) * 2) + (N * M) * q)
  else if a ∈ baseNames then
    C.labelStageGates q
  else if a ∈ finalNames then
    C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5
  else if a = "block.previousWire" then
    (q + 1) * C.correctedUnaryGates
  else if a = "block.inputWire" then
    (q + 1) * (N * M)
  else if a = "sorter.wireMap" then
    q + 1
  else if a = "feedback.selectedWire" then
    N * M
  else if a = "sorter.schedule.low" then
    paperSorterSteps (q + 1)
  else if a = "sorter.schedule.high" then
    paperSorterSteps (q + 1)
  else if a ∈ scheduleStackNames then
    StrongSpernerBitonicTaskFuel.sortNodes
      (Nat.clog 2 (q + 1))
  else 0

/-- The initial physical source parser has exact gate-table and output
array lengths, hence empty correct prefixes. -/
theorem initial_raw_prefixes
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    RawGatePrefixes C 0
        (initEnv (physicalArrayCapacity C q) bits) ∧
      RawOutputPrefix C 0
        (initEnv (physicalArrayCapacity C q) bits) := by
  constructor
  · refine ⟨PrefixFilled.zero _ _ ?_,
      PrefixFilled.zero _ _ ?_,
      PrefixFilled.zero _ _ ?_⟩
    all_goals
      simp [initEnv, physicalArrayCapacity,
        rawNames, decoderNames, labelNames,
        thresholdNames, parallelNames, rootNames,
        baseNames, finalNames,
        kindWords, firstOperandWords,
        secondOperandWords]
  · apply PrefixFilled.zero
    simp [initEnv, physicalArrayCapacity,
      rawNames, decoderNames, labelNames,
      thresholdNames, parallelNames, rootNames,
      baseNames, finalNames,
      outputAddressWords]

/-- The six final source arrays start with the exact sorter circuit
capacity and an empty correct prefix. -/
theorem initial_sorter_descriptor_prefix
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (bits : List ℕ) :
    DescriptorPrefixes
      (freePurifyStrongSpernerSorterCircuit
        C hM q) 0
      (initEnv (physicalArrayCapacity C q) bits) := by
  intro f
  apply PrefixFilled.zero
  cases f <;>
    simp [initEnv, physicalArrayCapacity,
      rawNames, decoderNames, labelNames,
      thresholdNames, parallelNames, rootNames,
      baseNames, finalNames,
      DescriptorField.arrayName,
      DescriptorField.table,
      freePurifyStrongSpernerSorterCircuit]

/-- Separate parallel and initial working-map array capacities. -/
theorem initial_parallel_work_lengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    ((initEnv (physicalArrayCapacity C q) bits).arrs
        "parallel.kind").length =
          (q + 1) * C.correctedUnaryGates ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
        "parallel.arg0").length =
          (q + 1) * C.correctedUnaryGates ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
        "parallel.arg1").length =
          (q + 1) * C.correctedUnaryGates ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
        "sorter.wireMap").length = q + 1 ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
        "feedback.selectedWire").length =
          N * M := by
  simp [initEnv, physicalArrayCapacity,
    rawNames, decoderNames, labelNames,
    parallelNames, thresholdNames,
    rootNames, baseNames,
    finalNames]

/-- The three mutable task-stack arrays are allocated without any
preloaded task data. The fixed generator pushes its root task itself. -/
theorem initial_schedule_stack_lengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "schedule.stack.tag").length =
        StrongSpernerBitonicTaskFuel.sortNodes
          (Nat.clog 2 (q + 1)) ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "schedule.stack.level").length =
        StrongSpernerBitonicTaskFuel.sortNodes
          (Nat.clog 2 (q + 1)) ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "schedule.stack.offset").length =
        StrongSpernerBitonicTaskFuel.sortNodes
          (Nat.clog 2 (q + 1)) := by
  simp [initEnv, physicalArrayCapacity,
    rawNames, decoderNames, labelNames,
    parallelNames, thresholdNames,
    rootNames, baseNames,
    finalNames, scheduleStackNames]

/-- The two physical output schedule arrays have the exact checked
network length in a zero-initialized source environment. -/
theorem initial_schedule_output_lengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "sorter.schedule.low").length =
        (StrongSpernerSorterScheduleWords.lowWords
          (q + 1)).length ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "sorter.schedule.high").length =
        (StrongSpernerSorterScheduleWords.highWords
          (q + 1)).length := by
  simp [initEnv, physicalArrayCapacity,
    rawNames, decoderNames, labelNames,
    parallelNames, thresholdNames,
    rootNames, baseNames,
    finalNames, scheduleStackNames,
    StrongSpernerSorterScheduleWords.lowWords,
    StrongSpernerSorterScheduleWords.highWords]

/-- The standalone unary threshold circuit has its own short bank.
The corrected label circuit later uses the longer `label.*` bank. -/
theorem initial_threshold_bank_lengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "threshold.kind").length =
        unaryDecoderThresholdGates M ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "threshold.arg0").length =
        unaryDecoderThresholdGates M ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "threshold.arg1").length =
        unaryDecoderThresholdGates M := by
  simp [initEnv, physicalArrayCapacity,
    rawNames, decoderNames, labelNames,
    thresholdNames, parallelNames, rootNames,
    baseNames, finalNames,
    scheduleStackNames]

/-- The longer decoder bank and its coordinate-output lookup array
are zero-initialized at their exact required physical capacities. -/
theorem initial_decoder_bank_lengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "decoder.kind").length =
        unaryDecoderGates M ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "decoder.arg0").length =
        unaryDecoderGates M ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "decoder.arg1").length =
        unaryDecoderGates M ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "unary.decoderOutput").length =
        N * Nat.size M := by
  simp [initEnv, physicalArrayCapacity,
    rawNames, decoderNames, labelNames,
    thresholdNames, parallelNames, rootNames,
    baseNames, finalNames, scheduleStackNames]

/-- The corrected unary label stage owns a separate longer
three-column bank, initially zero-filled at its exact gate count. -/
theorem initial_label_bank_lengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "label.kind").length = C.correctedUnaryGates ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "label.arg0").length = C.correctedUnaryGates ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "label.arg1").length = C.correctedUnaryGates := by
  simp [initEnv, physicalArrayCapacity,
    rawNames, decoderNames, labelNames,
    thresholdNames, parallelNames, rootNames,
    baseNames, finalNames, scheduleStackNames]

/-- The rotated short free/PURIFY bank is stored in the six
`root.*` columns; the longer preliminary table uses `base.*`. -/
theorem initial_root_bank_lengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "root.tag0").length =
        ((11 + (N * M) * 2) + (N * M) * q) ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "root.tag1").length =
        ((11 + (N * M) * 2) + (N * M) * q) ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "root.arity").length =
        ((11 + (N * M) * 2) + (N * M) * q) ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "root.first").length =
        ((11 + (N * M) * 2) + (N * M) * q) ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "root.second").length =
        ((11 + (N * M) * 2) + (N * M) * q) ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "root.third").length =
        ((11 + (N * M) * 2) + (N * M) * q) := by
  simp [initEnv, physicalArrayCapacity,
    rawNames, decoderNames, labelNames,
    thresholdNames, parallelNames, rootNames,
    baseNames, finalNames, scheduleStackNames]

/-- The intermediate preliminary circuit has its own six
`base.*` columns; the final sorter circuit uses `source.*`. -/
theorem initial_preliminary_bank_lengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "base.tag0").length = C.labelStageGates q ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "base.tag1").length = C.labelStageGates q ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "base.arity").length = C.labelStageGates q ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "base.first").length = C.labelStageGates q ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "base.second").length = C.labelStageGates q ∧
    ((initEnv (physicalArrayCapacity C q) bits).arrs
      "base.third").length = C.labelStageGates q := by
  simp [initEnv, physicalArrayCapacity,
    rawNames, decoderNames, labelNames,
    thresholdNames, parallelNames, rootNames,
    baseNames, finalNames, scheduleStackNames]

end StrongSpernerPhysicalArrayCapacities
end FairDivision.FE.Hardness
