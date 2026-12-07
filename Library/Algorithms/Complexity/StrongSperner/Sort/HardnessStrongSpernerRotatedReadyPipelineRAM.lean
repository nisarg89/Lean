import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalRootBankRAM
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPreliminaryConstantsRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerPaperSorterPrefixPhysicalRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalArrayCapacities
import Mathlib.Tactic

/-!
# Physical root bank and input map to rotated preliminary readiness

This program fills the short free/PURIFY root table, writes the
copied unary input-wire map, and sets the two fixed constant-wire
references. Its output is the exact `RotatedPaperReady` contract of
the already written preliminary-to-sorter producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRotatedReadyPipelineRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerPhysicalRootBankRAM
open StrongSpernerPurifyInputMapPipelineRAM
open StrongSpernerPurifyInputCellRAM
open StrongSpernerPreliminaryConstantsRAM
open StrongSpernerPaperSorterPrefixPhysicalRAM
open StrongSpernerThreeBankRotationRAM
open StrongSpernerParallelSeparateBankRAM
open StrongSpernerCorrectedParallelBlockRAM
open StrongSpernerGateDescriptorRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGenericBoolGateMemory
open StrongSpernerBaseSeparateBankRAM
open MarketTagArrayPrefix
open RAMArrayBankRename

private def baseWires (N M q : ℕ) : ℕ :=
  (12 + (N * M) * 2) + (N * M) * (q * 2)
private def baseGates (N M q : ℕ) : ℕ :=
  (11 + (N * M) * 2) + (N * M) * q
private def boolGates
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) : ℕ :=
  (q + 1) * C.correctedUnaryGates

/-- Exact six-column capacity of the intermediate preliminary
circuit in `base.*`. -/
def PreliminaryBankLengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (σ : Env) : Prop :=
  (σ.arrs "base.tag0").length =
    C.labelStageGates q ∧
  (σ.arrs "base.tag1").length =
    C.labelStageGates q ∧
  (σ.arrs "base.arity").length =
    C.labelStageGates q ∧
  (σ.arrs "base.first").length =
    C.labelStageGates q ∧
  (σ.arrs "base.second").length =
    C.labelStageGates q ∧
  (σ.arrs "base.third").length =
    C.labelStageGates q

theorem initialPreliminaryBankLengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    PreliminaryBankLengths C q
      (initEnv
        (StrongSpernerPhysicalArrayCapacities.physicalArrayCapacity
          C q) bits) :=
  StrongSpernerPhysicalArrayCapacities.initial_preliminary_bank_lengths
    C q bits

@[simp] theorem rotate_parallel_kind :
    threeBankRotation "parallel.kind" =
      "parallel.kind" := by decide
@[simp] theorem rotate_parallel_arg0 :
    threeBankRotation "parallel.arg0" =
      "parallel.arg0" := by decide
@[simp] theorem rotate_parallel_arg1 :
    threeBankRotation "parallel.arg1" =
      "parallel.arg1" := by decide
@[simp] theorem rotate_block_input :
    threeBankRotation "block.inputWire" =
      "block.inputWire" := by decide
@[simp] theorem rotate_block_previous :
    threeBankRotation "block.previousWire" =
      "block.previousWire" := by decide

private theorem parallel_rotate_iff
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (σ : Env) :
    ParallelBoolGateArrays Q
        (renameEnv threeBankRotation.symm σ) ↔
      ParallelBoolGateArrays Q σ := by
  simp [parallelBoolGateArrays_iff,
    renameEnv, rotate_parallel_kind,
    rotate_parallel_arg0,
    rotate_parallel_arg1]

private theorem preliminaryPrefix_zero_of_lengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ) (σ : Env)
    (h : PreliminaryBankLengths C q σ) :
    DescriptorPrefixes
      (freePurifyStrongSpernerCircuit C hM q)
      0 (renameEnv threeBankRotation.symm σ) := by
  rcases h with ⟨h0, h1, ha, hu, hv, hw⟩
  intro f
  cases f
  all_goals
    apply PrefixFilled.zero
    simp_all [DescriptorField.arrayName, DescriptorField.table_length, renameEnv,
      StrongSpernerCircuit.labelStageGates]

/-- The copied input-map writer's exact bounded-word premises. -/
structure InputMapWordBounds (N M q B : ℕ) : Prop where
  positive : 0 < q
  wordTwelve : 12 < B
  n : N < B
  m : M < B
  qBound : q < B
  nm : N * M < B
  twiceNM : 2 * (N * M) < B
  rootStart : 12 + 2 * (N * M) < B
  twiceQ : 2 * q < B
  lastPort : 2 * (q - 1) + 1 < B
  copies : q + 1 < B
  whole : (q + 1) * (N * M) < B
  cells : ∀ copy : Fin (q + 1),
    ∀ unary : Fin (N * M),
    (N * M) * copy.val < B ∧
    unary.val + (N * M) * copy.val < B ∧
    (q * 2) * unary.val < B ∧
    (12 + 2 * (N * M)) +
      (q * 2) * unary.val < B ∧
    2 * copy.val < B ∧
    2 * (q - 1) + 1 < B ∧
    (if copy.val < q then 2 * copy.val
     else 2 * (q - 1) + 1) < B ∧
    (12 + (N * M) * 2) +
      (q * 2) * unary.val +
      (if copy.val < q then 2 * copy.val
       else 2 * (q - 1) + 1) < B

/-- Scalar and bank conditions already established by the paper
numeric setup, parallel copier, and total-count setup. -/
def RotatedBaseInputReady
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (σ : Env) : Prop :=
  σ.vars "source.N" = N ∧
  σ.vars "source.M" = M ∧
  σ.vars "paper.nm" = N * M ∧
  σ.vars "paper.q" = q ∧
  RootBankLengths N M q σ ∧
  (σ.arrs "block.inputWire").length =
    (q + 1) * (N * M) ∧
  PreliminaryBankLengths C q σ ∧
  ParallelBoolGateArrays
    (correctedParallelLabelCircuit C hM q) σ ∧
  σ.vars "base.gate.count" =
    baseGates N M q ∧
  σ.vars "raw.gate.count" =
    boolGates C q ∧
  σ.vars "block.baseWires" =
    baseWires N M q ∧
  (σ.arrs "block.previousWire").length =
    boolGates C q ∧
  σ.vars "block.slot.count" = 9

def produceRotatedBaseInputReady : Com :=
  .seq setupAndProduceFreePurifyRoot
    (.seq setupAndProducePurifyInputMap
      setupPreliminaryConstants)

private theorem rootDescriptorArrays_frame
    {n G B K : ℕ} {cmd : Com} {σ τ : Env}
    (D : PureCircuit n G)
    (r : Run B cmd σ τ K)
    (h : RootDescriptorArrays D σ)
    (hFrame : ∀ field : String,
      field ∈ ["root.tag0", "root.tag1",
        "root.arity", "root.first",
        "root.second", "root.third"] →
      field ∉ cmd.warrs) :
    RootDescriptorArrays D τ := by
  change BaseDescriptorArrays D
    (renameEnv threeBankRotation.symm σ) at h
  change BaseDescriptorArrays D
    (renameEnv threeBankRotation.symm τ)
  obtain ⟨h0, h1, ha, hu, hv, hw⟩ :=
    (baseDescriptorArrays_iff D _).1 h
  apply (baseDescriptorArrays_iff D _).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hOld : σ.arrs "root.tag0" =
        tag0Table D := by
      simpa [renameEnv, rotate_base_tag0]
        using h0
    have hNew := (r.frame_arr "root.tag0"
      (hFrame _ (by decide))).trans hOld
    simpa [renameEnv, rotate_base_tag0]
      using hNew
  · have hOld : σ.arrs "root.tag1" =
        tag1Table D := by
      simpa [renameEnv, rotate_base_tag1]
        using h1
    have hNew := (r.frame_arr "root.tag1"
      (hFrame _ (by decide))).trans hOld
    simpa [renameEnv, rotate_base_tag1]
      using hNew
  · have hOld : σ.arrs "root.arity" =
        arityTable D := by
      simpa [renameEnv, rotate_base_arity]
        using ha
    have hNew := (r.frame_arr "root.arity"
      (hFrame _ (by decide))).trans hOld
    simpa [renameEnv, rotate_base_arity]
      using hNew
  · have hOld : σ.arrs "root.first" =
        firstAddressTable D := by
      simpa [renameEnv, rotate_base_first]
        using hu
    have hNew := (r.frame_arr "root.first"
      (hFrame _ (by decide))).trans hOld
    simpa [renameEnv, rotate_base_first]
      using hNew
  · have hOld : σ.arrs "root.second" =
        secondAddressTable D := by
      simpa [renameEnv, rotate_base_second]
        using hv
    have hNew := (r.frame_arr "root.second"
      (hFrame _ (by decide))).trans hOld
    simpa [renameEnv, rotate_base_second]
      using hNew
  · have hOld : σ.arrs "root.third" =
        thirdAddressTable D := by
      simpa [renameEnv, rotate_base_third]
        using hw
    have hNew := (r.frame_arr "root.third"
      (hFrame _ (by decide))).trans hOld
    simpa [renameEnv, rotate_base_third]
      using hNew

/-- This theorem closes the root, copied-input, and constant scalar
parts of `RotatedPaperReady`. -/
theorem produceRotatedBaseInputReady_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (hRoot : RootBankWordBounds N M q B)
    (hMap : InputMapWordBounds N M q B) :
    Spec B
      (RotatedBaseInputReady C hM q)
      produceRotatedBaseInputReady
      (fun σ τ =>
        RotatedPaperReady C hM q τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((16 +
        ((32 * 11 + 2) +
          ((12 + 4 + 64 + 4 + 4 + 4) *
            (N * M) + 6) +
          ((12 + ((53 + 8 + 4) * q + 6) +
            4 + 4) * (N * M) + 6))) +
        (26 +
          (((35 * (N * M) + 6 + 4) + 4) *
            (q + 1) + 6)) + 4) := by
  intro σ hReadyσ
  rcases hReadyσ with
    ⟨hNσ, hMσ, hNMσ, hqσ,
      hRootLengthσ, hMapLengthσ,
      hPrelimLengthσ, hParallelσ,
      hBaseCountσ, hRawCountσ,
      hWiresσ, hPreviousσ, hSlotσ⟩
  obtain ⟨υ, rRoot, hRootυ,
    hPurifyυ, hinRoot, houtRoot⟩ :=
    (setupAndProduceFreePurifyRoot_spec
      N M q B hRoot)
      σ ⟨hNMσ, hqσ, hRootLengthσ⟩
  have hNυ : υ.vars "source.N" = N := by
    rw [rRoot.frame_var "source.N" (by decide)]
    exact hNσ
  have hMυ : υ.vars "source.M" = M := by
    rw [rRoot.frame_var "source.M" (by decide)]
    exact hMσ
  have hMapLengthυ :
      (υ.arrs "block.inputWire").length =
        (q + 1) * (N * M) := by
    rw [rRoot.frame_arr "block.inputWire"
      (by decide)]
    exact hMapLengthσ
  obtain ⟨θ, rMap, hInputθ,
    _, hinMap, houtMap⟩ :=
    (setupAndProducePurifyInputMap_spec
      hMap.positive hMap.wordTwelve
      hMap.n hMap.m hMap.qBound
      hMap.nm hMap.twiceNM hMap.rootStart
      hMap.twiceQ hMap.lastPort
      hMap.copies hMap.whole hMap.cells)
      υ ⟨hNυ, hMυ, hPurifyυ,
        hMapLengthυ⟩
  have hRootθ : RootDescriptorArrays
      (freePurifyCircuit N M q) θ :=
    rootDescriptorArrays_frame _ rMap hRootυ
      (by intro field hfield
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          simp at hfield)
  obtain ⟨τ, rConst, hZeroτ,
    hOneτ⟩ :=
    (setupPreliminaryConstants_spec B
      hMap.wordTwelve) θ trivial
  have hRootτ : RootDescriptorArrays
      (freePurifyCircuit N M q) τ :=
    rootDescriptorArrays_frame _ rConst hRootθ
      (by intro field hfield
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          rcases List.mem_cons.mp hfield with hfield | hfield
          · subst field; decide
          simp at hfield)
  have hPrelimLengthτ :
      PreliminaryBankLengths C q τ := by
    dsimp [PreliminaryBankLengths] at hPrelimLengthσ ⊢
    rcases hPrelimLengthσ with
      ⟨h0, h1, ha, hu, hv, hw⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rConst.frame_arr "base.tag0"
        (by decide), rMap.frame_arr "base.tag0"
        (by decide), rRoot.frame_arr "base.tag0"
        (by decide)]; exact h0
    · rw [rConst.frame_arr "base.tag1"
        (by decide), rMap.frame_arr "base.tag1"
        (by decide), rRoot.frame_arr "base.tag1"
        (by decide)]; exact h1
    · rw [rConst.frame_arr "base.arity"
        (by decide), rMap.frame_arr "base.arity"
        (by decide), rRoot.frame_arr "base.arity"
        (by decide)]; exact ha
    · rw [rConst.frame_arr "base.first"
        (by decide), rMap.frame_arr "base.first"
        (by decide), rRoot.frame_arr "base.first"
        (by decide)]; exact hu
    · rw [rConst.frame_arr "base.second"
        (by decide), rMap.frame_arr "base.second"
        (by decide), rRoot.frame_arr "base.second"
        (by decide)]; exact hv
    · rw [rConst.frame_arr "base.third"
        (by decide), rMap.frame_arr "base.third"
        (by decide), rRoot.frame_arr "base.third"
        (by decide)]; exact hw
  have hParallelτ : ParallelBoolGateArrays
      (correctedParallelLabelCircuit C hM q) τ := by
    obtain ⟨h0, h1, ha⟩ :=
      (parallelBoolGateArrays_iff _ σ).1 hParallelσ
    apply (parallelBoolGateArrays_iff _ τ).2
    refine ⟨?_, ?_, ?_⟩
    · rw [rConst.frame_arr "parallel.kind"
        (by decide), rMap.frame_arr "parallel.kind"
        (by decide), rRoot.frame_arr "parallel.kind"
        (by decide)]; exact h0
    · rw [rConst.frame_arr "parallel.arg0"
        (by decide), rMap.frame_arr "parallel.arg0"
        (by decide), rRoot.frame_arr "parallel.arg0"
        (by decide)]; exact h1
    · rw [rConst.frame_arr "parallel.arg1"
        (by decide), rMap.frame_arr "parallel.arg1"
        (by decide), rRoot.frame_arr "parallel.arg1"
        (by decide)]; exact ha
  have hFrameScalar
      (name : String)
      (hRootName : name ∉
        setupAndProduceFreePurifyRoot.wvars)
      (hMapName : name ∉
        setupAndProducePurifyInputMap.wvars)
      (hConstName : name ∉
        setupPreliminaryConstants.wvars) :
      τ.vars name = σ.vars name := by
    rw [rConst.frame_var name hConstName,
      rMap.frame_var name hMapName,
      rRoot.frame_var name hRootName]
  have hInputτ : τ.arrs "block.inputWire" =
      purifyInputWireWords N M q := by
    rw [rConst.frame_arr "block.inputWire"
      (by decide)]
    exact hInputθ
  have hPrelimEmptyτ :
      DescriptorPrefixes
        (freePurifyStrongSpernerCircuit
          C hM q) 0
        (renameEnv threeBankRotation.symm τ) :=
    preliminaryPrefix_zero_of_lengths
      C hM q τ hPrelimLengthτ
  have hConstants :=
    preliminary_constant_addresses
      N M q (boolGates C q)
  have hReadyτ : RotatedPaperReady C hM q τ := by
    dsimp [RotatedPaperReady]
    refine ⟨hRootτ,
      (parallel_rotate_iff _ τ).2 hParallelτ,
      ?_, hPrelimEmptyτ, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (hFrameScalar "base.gate.count" (by decide) (by decide) (by decide)).trans hBaseCountσ
    · exact (hFrameScalar "raw.gate.count" (by decide) (by decide) (by decide)).trans hRawCountσ
    · exact (hFrameScalar "block.baseWires" (by decide) (by decide) (by decide)).trans hWiresσ
    · simp only [renameEnv, Equiv.symm_symm, rotate_block_previous]
      rw [rConst.frame_arr "block.previousWire"
        (by decide), rMap.frame_arr
          "block.previousWire" (by decide),
        rRoot.frame_arr "block.previousWire"
          (by decide)]
      exact hPreviousσ
    · exact hZeroτ.trans hConstants.1.symm
    · exact hOneτ.trans hConstants.2.symm
    · simp only [renameEnv, Equiv.symm_symm, rotate_block_input]
      exact hInputτ.trans (purifyInputWireWords_preliminary N M q (boolGates C q))
    · exact (hFrameScalar "block.slot.count" (by decide) (by decide) (by decide)).trans hSlotσ
  refine ⟨τ, ?_, hReadyτ, ?_, ?_⟩
  · simpa only [produceRotatedBaseInputReady,
      Nat.add_assoc] using
        rRoot.seq (rMap.seq rConst)
  · exact (rConst.frame_inp (by decide)).trans
      (hinMap.trans hinRoot)
  · exact (rConst.out_eq (by decide)).trans
      (houtMap.trans houtRoot)

end StrongSpernerRotatedReadyPipelineRAM
end FairDivision.FE.Hardness
