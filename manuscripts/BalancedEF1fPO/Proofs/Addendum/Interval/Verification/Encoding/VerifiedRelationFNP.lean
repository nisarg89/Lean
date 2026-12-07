import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.RelationFNP
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicInputValidationProvider

/-! Polynomial verifiability on the original signed interval input and owner output words. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval

theorem interval_mem_FNP : intervalRelation ∈ Complexity.FNP := by
  exact RelationFNP.relation_mem_FNP SpernerPublicInputValidation.valid_pred

end FairDivision.FE.MixedManna.Interval
