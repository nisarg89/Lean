import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerCanonicalStreamCoreFP

/-! The existing capped header and bounded suffix operations, separated from
rational-entry canonicality validation. Declaration names and bodies are
unchanged; the full input validator reexports this unique owner. -/

set_option autoImplicit false

namespace FairDivision.FE.SpernerPublicInputValidation

open Complexity Complexity.Tactic.PolyTime
open FairDivision.Optimization
open SpernerCanonicalStreamFP Hardness

abbrev Word := List Bool

def cap (input : Word) : ℕ := input.length + 1

def agents (input : Word) : ℕ :=
  PublicNaturalFieldFP.readCapped cap id input

def items (input : Word) : ℕ :=
  PublicNaturalFieldFP.readCapped cap PublicNaturalFieldFP.skip input

def count (input : Word) : ℕ := agents input * items input

def table (input : Word) : Word :=
  PublicNaturalFieldFP.skip (PublicNaturalFieldFP.skip input)

theorem agents_unary : UnaryFn agents :=
  PublicNaturalFieldFP.readCapped_unary
    ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)) id_mem_FP

theorem items_unary : UnaryFn items :=
  PublicNaturalFieldFP.readCapped_unary
    ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)) PublicNaturalFieldFP.skip_mem_FP

theorem count_unary : UnaryFn count := agents_unary.mul items_unary

theorem table_mem_FP : table ∈ FP :=
  mem_FP_comp PublicNaturalFieldFP.skip_mem_FP PublicNaturalFieldFP.skip_mem_FP

def advance (bits : Word) (k : ℕ) : Word :=
  UniformBoundedLoop.run entrySkip (fun _ => bits) (fun _ => k)
    (fun _ => bits.length) []

private theorem entry_iterate_length (bits : Word) (j : ℕ) :
    (entrySkip^[j] bits).length ≤ bits.length := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (entrySkip_length _).trans ih

theorem advance_eq (bits : Word) (k : ℕ) : advance bits k = entrySkip^[k] bits := by
  apply UniformBoundedLoop.run_exact
  intro j _
  exact entry_iterate_length bits j

/-- The two-input implementation is used inside the upstream bounded
quantifier; both the index and the remaining stream have polynomial size. -/
def indexedSuffix (z : Word) : Word :=
  UniformBoundedLoop.run entrySkip (fun w => table (pairFst w))
    (fun w => (pairSnd w).length) (fun w => (table (pairFst w)).length) z

theorem indexedSuffix_mem_FP : indexedSuffix ∈ FP := by
  have hTable : (fun w : Word => table (_root_.Complexity.pairFst w)) ∈ FP :=
    mem_FP_comp (f := _root_.Complexity.pairFst) (g := table)
      Cobham.fstBlock_mem_FP table_mem_FP
  exact UniformBoundedLoop.run_mem_FP entrySkip_mem_FP hTable UnaryFn.index
    (UnaryFn.length hTable)

theorem indexedSuffix_pair (input : Word) (k : ℕ) :
    indexedSuffix (pair input (List.replicate k true)) = advance (table input) k := by
  rw [advance_eq]
  have h := UniformBoundedLoop.run_exact entrySkip
    (fun w => table (_root_.Complexity.pairFst w))
    (fun w => (_root_.Complexity.pairSnd w).length)
    (fun w => (table (_root_.Complexity.pairFst w)).length)
    (_root_.Complexity.pair input (List.replicate k true)) (by
      intro j _
      simpa only [_root_.Complexity.pairFst_pair] using entry_iterate_length (table input) j)
  simpa only [indexedSuffix, _root_.Complexity.pairFst_pair,
    _root_.Complexity.pairSnd_pair, List.length_replicate] using h

def finalSuffix (input : Word) : Word :=
  UniformBoundedLoop.run entrySkip table count (fun z => (table z).length) input

theorem finalSuffix_mem_FP : finalSuffix ∈ FP :=
  UniformBoundedLoop.run_mem_FP entrySkip_mem_FP table_mem_FP count_unary
    (UnaryFn.length table_mem_FP)

theorem finalSuffix_eq (input : Word) :
    finalSuffix input = advance (table input) (count input) := by
  rw [advance_eq]
  apply UniformBoundedLoop.run_exact
  intro j _
  exact entry_iterate_length (table input) j

end FairDivision.FE.SpernerPublicInputValidation
