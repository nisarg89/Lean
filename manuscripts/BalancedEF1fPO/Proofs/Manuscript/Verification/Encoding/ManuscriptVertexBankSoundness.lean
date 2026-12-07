import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ManuscriptRetainedSlots
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Geometry.SpernerRetainedCommonGuarantees
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicAllocationRelation
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScalingEquivalences
import FairDivision.Computation.Optimization.Flow.ResidualEF11
import FairDivision.Computation.Optimization.Flow.ResidualSwapEF

/-! Original-input soundness of the allocations retained in a panchromatic cell. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.ManuscriptVertexBankSoundness
open CRNT.Analysis.SpernerN SpernerND SpernerUniformIntegerPreprocessRAM
open SpernerRetainedCommonGuarantees FairDivision.Optimization

def original (a : Case) : SpernerPublicAllocationRelation.Instance :=
  ⟨n a, a.m, Nat.succ_pos a.d, a.values⟩

/-- A rainbow cell has a vertex whose retained allocation passes the original relation. -/
theorem accepts (a : Case) {q : ℕ} (hq : 0 < q) (c : Cell a.d q)
    (F : SpernerRationalGridQueryFamily (d := a.d) (q := q)
      (scaled a) (rho a) (eps a) (lam a) (box a))
    (kkt : ∀ p : Pt a.d q, Nonempty
      (SpernerRationalQPKKT (scaled a) (rho a) (box a) (lam a)
        (kuhnRationalGridPoint p) (F.query p).dual))
    (pan : isPanchromatic (F.color a.enoughItems membershipGamma (delta a)) c.simplexVerts)
    (fine : SpernerRecordedSlotCommonLP.mesh (scaled a) (rho a) (eps a) (lam a)
      (box a) membershipGamma (delta a) ≤ q) :
    ∃ k : Fin (a.d + 1), SpernerPublicAllocationRelation.relation
      (SpernerPublicAllocationRelation.source (original a))
      (allocationBits (F.query (c.vertex k)).allocation.1) := by
  obtain ⟨T, w, hw, regions, kept⟩ := ManuscriptRetainedSlots.common hq a.enoughItems
    (scaled a) (rho a) (eps a) (lam a) (box a) membershipGamma (delta a) c F kkt pan fine
  obtain ⟨⟨i, fair⟩, fpo⟩ := accepts_and_fpo a T w hw regions
  obtain ⟨k, _, sameSlots⟩ := kept i
  let A := (T i).allocation
  have same : A.1 = (F.query (c.vertex k)).allocation.1 :=
    congrArg (fun slots : SpernerSignedSlotAssignment (n a) a.m => slots.allocation) sameSlots
  have hn : 0 < n a := Nat.succ_pos a.d
  have residual := (rationalFairnessTest_eq_true_iff hn a.enoughItems (scaled a) A).mp fair
  refine ⟨k, (SpernerPublicAllocationRelation.relation_on_source _ _).mpr
    ⟨A.1, congrArg allocationBits same.symm, A.2, ?_, ?_, ?_⟩⟩
  · exact (fixedAgentProductScaled_ef11_iff a.values A.1).mp
      (ef11_of_fairnessResidual_nonpos hn a.enoughItems _ A residual)
  · exact (fixedAgentProductScaled_fpo_iff a.values A.1).mp (fpo i)
  · intro div
    exact (fixedAgentProductScaled_swapEF_iff a.values A.1).mp
      (swapEF_of_fairnessResidual_nonpos hn a.enoughItems div _ A residual)

end FairDivision.FE.MixedManna.ManuscriptVertexBankSoundness
