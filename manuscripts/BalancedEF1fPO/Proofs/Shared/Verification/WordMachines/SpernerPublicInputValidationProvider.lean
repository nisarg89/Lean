import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExistingSyntacticValidationParent
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExistingInputValidationParent
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExistingCanonicalEntryNativeStepProvider

/-!
# Exact canonical public-input validity: selected native provider

The existing syntactic-validation and decoder-characterization parents are
instantiated with the actual one-entry parser/writer implementation. This
avoids importing the unrelated general price-array traversal. No parser
specification, final validity statement, or FP certificate is assumed here.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerPublicInputValidation

/-- The exact native decoder is polynomially decidable on every Boolean word. -/
theorem valid_pred : Complexity.FPPred
    (fun input => (SpernerPublicAllocationRelation.decode input).isSome) :=
  FEBlueprint.ExistingInputValidationParent.valid_pred
    (FEBlueprint.ExistingSyntacticValidationParent.validator_children
      FEBlueprint.ExistingCanonicalEntryNativeStepProvider.entryChildren)

end FairDivision.FE.SpernerPublicInputValidation

#print axioms FairDivision.FE.SpernerPublicInputValidation.valid_pred
