import AdditamentCore.Certificate
import Voting.Ordinal.Budget34Witness
import AdditamentCore.Proofs.Entropy.Bounds
import AdditamentCore.Proofs.Entropy.Sharpness
import AdditamentCore.Proofs.Computation.Complexity

/-! Endpoint type checks and transitive axiom reports. -/

open AdditamentPB

#check (AdditamentPB.theorem1 : Spec.theorem1)
#check (AdditamentPB.theorem2 : Spec.theorem2)
#check (AdditamentPB.theorem3 : Spec.theorem3)
#check (AdditamentPB.theorem4 : Spec.theorem4)
#check (AdditamentPB.theorem5 : Spec.theorem5)
#check (AdditamentPB.theorem6 : Spec.theorem6)

#print axioms AdditamentPB.theorem1
#print axioms AdditamentPB.theorem2
#print axioms AdditamentPB.theorem3
#print axioms AdditamentPB.theorem4
#print axioms AdditamentPB.theorem5
#print axioms AdditamentPB.theorem6

#print axioms AdditamentPB.Election.coreUpToOne_of_additamentCore
#print axioms AdditamentPB.Election.approval_integral_cores
#print axioms AdditamentPB.Election.approval_plus_iff
#print axioms AdditamentPB.Election.approvalCorePlus_iff_bgpCorePlus
#print axioms AdditamentPB.Election.justifiedCore_of_lindahl1
#print axioms AdditamentPB.droop_equality_example
#print axioms AdditamentPB.strict_preference_example
#print axioms AdditamentPB.Election.bgpAssignment_iff
#print axioms AdditamentPB.Ordinal.copy_reduction
#print axioms AdditamentPB.Ordinal.exists_budget34_profile
#print axioms AdditamentPB.harmonicEntropy_deletion
#print axioms AdditamentPB.harmonicWinner_stable
#print axioms AdditamentPB.harmonicWinner_stable_payments
#print axioms AdditamentPB.harmonicWinner_fractional_bound
#print axioms AdditamentPB.entropySharpElection_strict_score
#print axioms AdditamentPB.entropySharpElection_unique
#print axioms AdditamentPB.entropySharpElection_grand_objection

#print axioms AdditamentPB.no_uniform_fractional_droop_shift
#print axioms AdditamentPB.rationalSearch_correct
