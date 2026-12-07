import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnRationalQueryFamily
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotPointwiseCommonRegion
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotCommonLPAffine
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPIntegralDominance

/-! An exact two-LP price and a retained optimal slot assignment determine the manuscript's closed label region. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FairDivision.FE.MixedManna.ManuscriptQueryRegion
theorem retained {n m : ℕ} (hn : 0<n) (hm : n ≤ m) (v : Fin n→Fin m→ℚ)
    (rho eps lam box gamma delta : ℚ) (w : Fin n→ℚ)
    (Q : SpernerRationalLabelQuery v rho eps lam box w) (cert : SpernerRationalQPKKT v rho box lam w Q.dual) :
    ∃ (T : SpernerRecordedSlotCommonTemplate n m) (z : SpernerRecordedSlotCommonAux n m),
      T.base.slots=Q.slots ∧ SpernerRecordedSlotCommonQ hn hm v rho eps lam box gamma delta
        (fun _=>T) (Q.label hn hm gamma delta) w z := by
  let sign:=spernerPriceSign Q.dual.price
  have hp : SpernerRecordedSignCompatible sign Q.dual.price:=spernerPriceSign_compatible _
  have hs : Q.slots.FeasibleForSign sign:=Q.slots.feasibleForCanonicalSign _ Q.slotsFeasible
  let alpha:=spernerRationalWeight n rho w
  have best (S : SpernerSignedSlotAssignment n m) (hf : S.FeasibleForSign sign) :
      spernerRecordedSlotScore v alpha Q.dual.price eps sign S ≤ spernerRecordedSlotScore v alpha Q.dual.price eps sign Q.slots := by
    rw [spernerRecordedSlotScore_eq_pointwise _ _ _ _ sign hp S,spernerRecordedSlotScore_eq_pointwise _ _ _ _ sign hp Q.slots]
    apply Q.slotsMax S
    simpa only [sign,SpernerSignedSlotAssignment.Feasible,SpernerSignedSlotAssignment.FeasibleForSign] using hf
  obtain ⟨u,hu⟩:=exists_spernerRecordedSlotLPWitness_of_dominance v eps sign Q.slots alpha Q.dual.price hp hs
    (spernerRecordedSlotLP_integralDominance _ _ _ _ _) best
  let base : SpernerRecordedSlotQueryTemplate n m:=⟨cert.active,sign,Q.slots⟩
  have hr : SpernerRecordedSlotQueryRegion base v rho eps lam box w Q.dual cert.multiplier u :=
    ⟨cert.feasible,cert.multiplier_nonneg,cert.tight,cert.stationary,hu⟩
  let T:=SpernerRecordedSlotCommonTemplate.atQuery hn hm v rho gamma delta w base hs
  let z : SpernerRecordedSlotCommonAux n m:=⟨Q.dual,cert.multiplier,u⟩
  exact ⟨T,z,rfl,hr.rowsHold,SpernerRecordedSlotCommonTemplate.atQuery_branchConsistent _ _ _ _ _ _ _ _ _,
    SpernerRecordedSlotCommonTemplate.atQuery_labelRows hn hm v rho gamma delta w base hs⟩
end FairDivision.FE.MixedManna.ManuscriptQueryRegion
