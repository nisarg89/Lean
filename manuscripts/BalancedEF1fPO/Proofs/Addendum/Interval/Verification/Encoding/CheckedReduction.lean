import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.ActualReduction
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.ReductionParent
import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.KuhnPointerAgreement
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.KuhnCandidateWords

/-! The interval instance of the shared literal directed End-of-Line graph. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.CheckedReduction
open FairDivision.Optimization Complexity CRNT.Analysis.SpernerN

private theorem exact_pointers (A : KuhnPointerPrograms.Attempt) :
    ActualReduction.PointerAgreement
      (KuhnPointerAgreement.pointers A ActualPublicGrid.colour ActualPublicGrid.physical.2.1) := by
  constructor
  · intro source d q
    simp [KuhnPointerAgreement.pointers]
  · intro source d q top _ _ reads word width
    refine KuhnPointerAgreement.agrees A ActualPublicGrid.colour ActualPublicGrid.physical.2.1
      source top (fun p => ?_) word width
    simpa only [List.length_replicate] using congrArg List.length (reads p)

noncomputable def pointers : FPWordPointerPair :=
  KuhnPointerAgreement.pointers KuhnCandidateWords.attempt ActualPublicGrid.colour ActualPublicGrid.physical.2.1

theorem agreement : ActualReduction.PointerAgreement pointers :=
  exact_pointers KuhnCandidateWords.attempt

theorem membership : intervalRelation ∈ GameTheory.Complexity.PPAD :=
  ReductionParent.membership {
    source := ActualReduction.source pointers
    source_fp := ActualReduction.source_fp pointers
    answer := ActualReduction.answer
    answer_fp := ActualReduction.answer_fp
    solves := ActualReduction.solves agreement
  }

end FairDivision.FE.MixedManna.Interval.CheckedReduction
