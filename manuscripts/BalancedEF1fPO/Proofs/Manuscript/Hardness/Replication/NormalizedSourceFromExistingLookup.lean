import ArithmeticPrograms.Machines.FPWordPredicates

/-!
# A fixed finite lookup for the normalization program

The old goods alphabet is fixed once its hardness constant T is selected.
Consequently every normalized entry a/b is one of finitely many fixed
rational words. This adapter certifies native List.lookup on a fixed table
using existing FP word equality and conditional composition. There is no
runtime rational division/gcd, new codec, or machine simulation here.
-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedSourceFromExisting

open Complexity
open FairDivision.Optimization

/-- Native lookup in one fixed finite table of ordinary Boolean words is FP.
The table is selected before the input word; its size is part of the fixed
program, not a claimed constant for tables provided as runtime input. -/
theorem fixed_word_lookup_mem_FP (rules : List ((List Bool) × (List Bool))) :
    (fun input => (rules.lookup input).getD []) ∈ FP := by
  induction rules with
  | nil => simpa using (constFn_mem_FP ([] : List Bool))
  | cons rule rest ih =>
      rcases rule with ⟨key, value⟩
      have hTest : FPPred (fun input : List Bool => input = key) :=
        FPWordPredicates.wordEq id_mem_FP (constFn_mem_FP key)
      apply mem_FP_of_eq (hTest.ite_mem_FP (constFn_mem_FP value) ih)
      intro input
      by_cases h : input = key
      · simp [List.lookup_cons, h]
      · simp [List.lookup_cons, h, beq_false_of_ne h]

/-- Reuse the fixed lookup after any already supplied FP field reader. -/
theorem fixed_word_lookup_after_reader_mem_FP
    (rules : List ((List Bool) × (List Bool)))
    (read : List Bool → List Bool) (hRead : read ∈ FP) :
    (fun input => (rules.lookup (read input)).getD []) ∈ FP :=
  mem_FP_comp hRead (fixed_word_lookup_mem_FP rules)

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.fixed_word_lookup_mem_FP
#print axioms FEBlueprint.NormalizedSourceFromExisting.fixed_word_lookup_after_reader_mem_FP
