import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.ExistingReductionParent
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ManuscriptFewItems
import BalancedEF1fPO.Proofs.Manuscript.Verification.WordMachines.SpernerPublicFNPImplementation
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Geometry.SpernerTrivialBoundaryFP

/-! The three ordinary instance cases on the original valuation and owner words. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FairDivision.FE.MixedManna.ManuscriptReductionParent
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime
open GameTheory.Complexity GameTheory.Complexity.Backend
open SpernerPublicAllocationRelation

abbrev W := List Bool

structure LargeCase where
  source : W → W
  source_fp : source ∈ FP
  answer : W → W
  answer_fp : answer ∈ FP
  solves : ∀ (I : Instance) (y : W), 1 < I.n → I.n ≤ I.m →
    rawEndOfLineRelation (source (SpernerPublicAllocationRelation.source I)) y →
      relation (SpernerPublicAllocationRelation.source I) (answer (pair (SpernerPublicAllocationRelation.source I) y))

noncomputable def flags (z : W) := SpernerPublicDimensionFlagsFP.public (pairFst z)
noncomputable def trivial (z : W) := SpernerTrivialBoundaryFP.run (SpernerPublicRationalReaderTM2.run z)
noncomputable def recover (solver : LargeCase) (z : W) :=
  Cobham.selectHead (flags z) (solver.answer z)
    (Cobham.selectHead ((flags z).drop 1) (ManuscriptFewItems.solve (pairFst z)) (trivial (pairFst z)))

attribute [local irreducible] ManuscriptFewItems.solve SpernerTrivialBoundaryFP.run

theorem recover_fp (solver : LargeCase) : recover solver ∈ FP := by
  have h : flags ∈ FP := mem_FP_comp (g := SpernerPublicDimensionFlagsFP.public)
    Cobham.fstBlock_mem_FP SpernerPublicDimensionFlagsFP.public_mem_FP
  have s : trivial ∈ FP := mem_FP_comp (g := SpernerTrivialBoundaryFP.run)
    SpernerPublicRationalReaderTM2.run_mem_FP SpernerTrivialBoundaryFP.run_mem_FP
  have few : (fun z => ManuscriptFewItems.solve (pairFst z)) ∈ FP :=
    mem_FP_comp (g := ManuscriptFewItems.solve) Cobham.fstBlock_mem_FP ManuscriptFewItems.solve_fp
  have boundary : (fun z => trivial (pairFst z)) ∈ FP :=
    mem_FP_comp (g := trivial) Cobham.fstBlock_mem_FP s
  exact Cobham.selectHeadFn_mem_FP h solver.answer_fp
    (Cobham.selectHeadFn_mem_FP (drop_mem_FP h (UnaryFn.const 1)) few boundary)


theorem membership (solver : LargeCase) : relation ∈ PPAD := by
  apply FEBlueprint.ExistingReductionParent.membership
    ⟨solver.source, solver.source_fp, recover solver, recover_fp solver,
      SpernerPublicInputValidation.valid_pred, ?_⟩ SpernerPublicFNP.relation_mem_FNP
  intro a y edge
  have flagsEqual : flags (pair (source a) y) = SpernerPublicDimensionFlagsFP.bits a := by
    simp [flags, SpernerPublicDimensionFlagsFP.public_on_source]
  by_cases large : 1 < a.n ∧ a.n ≤ a.m
  · have notFew : ¬ (0 < a.m ∧ a.m < a.n) := by omega
    simpa [recover, flagsEqual, SpernerPublicDimensionFlagsFP.bits, large, notFew, Cobham.selectHead]
      using solver.solves a y large.1 large.2 edge
  · by_cases few : 0 < a.m ∧ a.m < a.n
    · have physical : (recover solver (pair (source a) y)) = ManuscriptFewItems.solve (source a) := by
        simp [recover, flagsEqual, SpernerPublicDimensionFlagsFP.bits, large, few, Cobham.selectHead]
      obtain ⟨A, spelling, guarantees⟩ := ManuscriptFewItems.correct a few.1 few.2
      exact (relation_on_source a _).mpr ⟨A, physical.trans spelling, guarantees⟩
    · have positive := a.positive
      have boundary : a.n = 1 ∨ a.m = 0 := by omega
      have physical : (recover solver (pair (source a) y)) = trivial (source a) := by
        simp [recover, flagsEqual, SpernerPublicDimensionFlagsFP.bits, large, few, Cobham.selectHead]
      let b : SpernerTrivialBoundaryFP.Input := ⟨a.n,a.m,a.positive,a.values,boundary⟩
      have spelling : trivial (source a) = allocationBits (SpernerTrivialBoundaryFP.allocation b) := by
        have h := SpernerTrivialBoundaryFP.run_on_input b
        simpa [trivial, source, SpernerPublicRationalReaderTM2.run_on_input,
          SpernerPublicRationalReaderTM2.outputWords,SpernerTrivialBoundaryFP.inputWords,
          SpernerValuationRowsTM2.inputWords,b] using h
      obtain ⟨hb, hf, hp, hs⟩ := SpernerTrivialBoundaryFP.guarantees b
      exact (relation_on_source a _).mpr ⟨_, physical.trans spelling, hb, hf, hp, fun _ => hs⟩


end FairDivision.FE.MixedManna.ManuscriptReductionParent
