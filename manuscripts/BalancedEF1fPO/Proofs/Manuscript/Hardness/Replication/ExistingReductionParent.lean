import GameTheoryComplexity.PPAD.Defs
import ArithmeticPrograms.Machines.FPWordPredicates
import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairCoreFP
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicAllocationRelation

/-!
# Existing public reduction: conditional implementation check

The program fields below are exactly the children consumed by
`SpernerPublicSearchReduction`: its actual large-case source, valid-source
answer decoder, public input validator, and every-answer correctness on
canonical ordinary inputs. The existing malformed-input guard and reduction
assembly are reproduced below, with those children as explicit parameters.
No new codec, complexity class, or chosen-answer restriction is introduced.

This conditional check does not supply the child machines. Closing it requires
inhabiting `Children` from the actual old implementation owners.
-/

set_option autoImplicit false
noncomputable section

namespace FEBlueprint.ExistingReductionParent

open FairDivision FairDivision.FE FairDivision.Optimization
open Complexity Complexity.Tactic.PolyTime
open GameTheory.Complexity GameTheory.Complexity.Backend
open SpernerPublicAllocationRelation

abbrev Word := List Bool

/-- Exact immediate children of the existing reduction body. -/
structure Children where
  source : Word → Word
  source_mem_FP : source ∈ FP
  validAnswer : Word → Word
  validAnswer_mem_FP : validAnswer ∈ FP
  inputValid : FPPred (fun input => (SpernerPublicAllocationRelation.decode input).isSome)
  every_raw_answer : ∀ (a : Instance) (target : Word),
    rawEndOfLineRelation (source (SpernerPublicAllocationRelation.source a)) target →
    relation (SpernerPublicAllocationRelation.source a)
      (validAnswer (pair (SpernerPublicAllocationRelation.source a) target))

variable (children : Children)

def answerBits (z : Word) : Word :=
  if (SpernerPublicAllocationRelation.decode (pairFst z)).isSome then
    children.validAnswer z else []

theorem answerBits_mem_FP : answerBits children ∈ FP :=
  (children.inputValid.comp Cobham.fstBlock_mem_FP).ite_mem_FP
    children.validAnswer_mem_FP (constFn_mem_FP [])

def answer (v : Fin 2 → Word) : Word := answerBits children (pair (v 0) (v 1))

theorem answer_mem_FPn : Cobham.FPn (answer children) :=
  FairDivision.FE.Hardness.PublicAnswerPairFP.paired_mem_FPn (answerBits_mem_FP children)

theorem answer_on_invalid (input target : Word)
    (h : SpernerPublicAllocationRelation.decode input = none) :
    answerBits children (pair input target) = [] := by
  simp [answerBits, h]

/-- The old proof's complete case split, including every malformed word. -/
theorem every_target_answer (input target : Word)
    (hTarget : rawEndOfLineRelation (children.source input) target) :
    relation input (answerBits children (pair input target)) := by
  cases hDecode : SpernerPublicAllocationRelation.decode input with
  | none =>
      rw [answer_on_invalid children input target hDecode]
      exact fallback input hDecode
  | some a =>
      have hSource := decode_some_source hDecode
      rw [← hSource] at hTarget ⊢
      simpa [answerBits, decode_source] using
        children.every_raw_answer a target hTarget

/-- The exact standard SearchReduction record is constructed, not assumed. -/
def reduction : SearchReduction relation rawEndOfLineRelation where
  instanceMap := children.source
  instanceMap_mem_FP := children.source_mem_FP
  decode := answer children
  decode_mem_FPn := answer_mem_FPn children
  sound := by
    intro input target hTarget
    simpa [answer] using every_target_answer children input target hTarget

/-- The manuscript membership parent, on the same existing relation. -/
theorem membership (children : Children) (verification : relation ∈ FNP) : relation ∈ PPAD :=
  ⟨verification, ⟨reduction children⟩⟩

end FEBlueprint.ExistingReductionParent

#print axioms FEBlueprint.ExistingReductionParent.reduction
#print axioms FEBlueprint.ExistingReductionParent.membership
