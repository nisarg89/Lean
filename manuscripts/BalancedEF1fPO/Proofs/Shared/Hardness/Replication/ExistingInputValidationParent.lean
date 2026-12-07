import ArithmeticPrograms.Machines.FPWordPredicates
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicAllocationRelation

/-!
# Existing input-validation parent

The last proof in `SpernerPublicInputValidation` consumes exactly a costed
syntactic validator and its all-word characterization by ordinary sources.
Its decoder and source are the existing public definitions. Below is that
same proof with only these two children left as parameters.
-/

set_option autoImplicit false

namespace FEBlueprint.ExistingInputValidationParent

open Complexity
open FairDivision.FE

structure Children where
  syntactic : List Bool → Prop
  syntactic_pred : FPPred syntactic
  syntactic_iff_source : ∀ input, syntactic input ↔
    ∃ a : SpernerPublicAllocationRelation.Instance,
      SpernerPublicAllocationRelation.source a = input

/-- Exact all-word input-validity API consumed by both the FNP verifier and
search reduction. This proves the existing parent, not its two child fields. -/
theorem valid_pred (children : Children) : FPPred
    (fun input => (SpernerPublicAllocationRelation.decode input).isSome) := by
  apply children.syntactic_pred.of_iff
  intro input
  rw [children.syntactic_iff_source]
  cases h : SpernerPublicAllocationRelation.decode input with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
      exact (SpernerPublicAllocationRelation.decode_eq_none_iff input).mp h
  | some a =>
      simp only [Option.isSome_some, eq_self_iff_true, iff_true]
      exact ⟨a, SpernerPublicAllocationRelation.decode_some_source h⟩

end FEBlueprint.ExistingInputValidationParent

#print axioms FEBlueprint.ExistingInputValidationParent.valid_pred
