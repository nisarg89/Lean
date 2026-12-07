import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.VerifiedRelationFNP
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.DegenerateWords
import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairCoreFP
import GameTheoryComplexity.PPAD.Defs

/-! Route the interval search to one raw End-of-Line computation. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.ReductionParent
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime
open GameTheory.Complexity GameTheory.Complexity.Backend

abbrev W := List Bool

/-- The circuit and answer decoder for genuine positive-dimensional instances. -/
structure LargeCase where
  source : W → W
  source_fp : source ∈ FP
  answer : W → W
  answer_fp : answer ∈ FP
  solves : ∀ (I : IntegralInput) (y : W), 0 < I.m → 1 < I.n →
    rawEndOfLineRelation (source I.word) y → intervalRelation I.word (answer (pair I.word y))

/-- Malformed and degenerate source cases are recognized on the original input. -/
noncomputable def recover (solver : LargeCase) (z : W) : W := by
  classical
  exact if IntegralSourceFields.valid (pairFst z) then
    if DegenerateWords.small (pairFst z) then DegenerateWords.zeroOwners (pairFst z) else solver.answer z
  else []

theorem recover_fp (solver : LargeCase) : recover solver ∈ FP := by
  classical
  have first := Cobham.fstBlock_mem_FP
  have valid := IntegralSourceFields.valid_pred SpernerPublicInputValidation.valid_pred
  obtain ⟨emptyOwners, small⟩ := DegenerateWords.physical
  exact (valid.comp first).ite_mem_FP
    ((small.comp first).ite_mem_FP (mem_FP_comp first emptyOwners) solver.answer_fp)
    (constFn_mem_FP [])

theorem every_raw_answer (solver : LargeCase) (x y : W)
    (h : rawEndOfLineRelation (solver.source x) y) :
    intervalRelation x (recover solver (pair x y)) := by
  classical
  by_cases valid : IntegralSourceFields.valid x
  · obtain ⟨I, rfl⟩ := (IntegralSourceFields.valid_iff x).mp valid
    by_cases small : DegenerateWords.small I.word
    · obtain ⟨A, same, yes⟩ := DegenerateWords.integral I ((DegenerateWords.on_input I).mp small)
      refine Or.inl ⟨I, A, rfl, ?_, yes⟩
      simpa only [recover, pairFst_pair, if_pos valid, if_pos small] using same
    · have casesExcluded : ¬ (I.m = 0 ∨ I.n = 1) :=
        fun degenerate => small ((DegenerateWords.on_input I).mpr degenerate)
      have positive := I.positive
      simpa only [recover, pairFst_pair, if_pos valid, if_neg small] using
        solver.solves I y (by omega) (by omega) h
  · refine Or.inr ⟨fun canonical => valid ((IntegralSourceFields.valid_iff x).mpr canonical), ?_⟩
    simp only [recover, pairFst_pair, if_neg valid]

theorem membership (solver : LargeCase) : intervalRelation ∈ PPAD := by
  refine ⟨interval_mem_FNP, ⟨{
    instanceMap := solver.source
    instanceMap_mem_FP := solver.source_fp
    decode := fun v => recover solver (pair (v 0) (v 1))
    decode_mem_FPn := Hardness.PublicAnswerPairFP.paired_mem_FPn (recover_fp solver)
    sound := ?_ }⟩⟩
  intro x y h
  simpa using every_raw_answer solver x y h

end FairDivision.FE.MixedManna.Interval.ReductionParent
