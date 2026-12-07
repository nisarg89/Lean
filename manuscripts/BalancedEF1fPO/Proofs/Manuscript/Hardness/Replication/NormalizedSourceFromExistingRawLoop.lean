import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingEntryNumbers
import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingRatioWords
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicInputStreamFP

/-!
# Actual bounded row-normalization word program

All runtime entry values come from fixed finite lookup tables. The native
ordinary-stream readers and existing Complexitylib unary maximum, division,
concatenation and composition services provide the actual FP proof. No
arbitrary rational operation is given unit cost. Dimensions are the existing
input-length-capped readers, so malformed huge headers cannot induce an
exponential loop. Agreement with the prescribed normalized table is a
separate exact semantic gate; this file certifies the literal program.

The native validation/stream proof owner is shared with membership. A missing
artifact for that owner is an existing-child preflight gate, not a new codec
or an assumption that its proofs already pass.
-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedSourceFromExisting.RawLoop

open Complexity
open FairDivision.FE
open FEBlueprint.NormalizedSourceFromExisting

abbrev Word := List Bool

/-- Read one ordinary canonical entry at the supplied unary row-major index. -/
def entryWord (z : Word) : Word :=
  SpernerCanonicalStreamFP.entryPrefix (SpernerPublicInputValidation.indexedSuffix z)

theorem entryWord_FP : entryWord ∈ FP :=
  mem_FP_comp SpernerPublicInputValidation.indexedSuffix_mem_FP
    SpernerCanonicalStreamFP.entryPrefix_mem_FP

def entryNumber (T : ℕ) (z : Word) : ℕ := integerEntryNumber T (entryWord z)

theorem entryNumber_unary (T : ℕ) : UnaryFn (entryNumber T) :=
  (integerEntryNumber_unary T).comp entryWord_FP

/-- On pair(pair(input,row),column), read row*n+column in the original table. -/
def rowEntryArgument (z : Word) : Word :=
  pair (pairFst (pairFst z))
    (List.replicate
      ((pairSnd (pairFst z)).length * SpernerPublicInputValidation.agents (pairFst (pairFst z)) +
        (pairSnd z).length) true)

theorem rowEntryArgument_FP : rowEntryArgument ∈ FP := by
  have hSource : (fun z : Word => pairFst (pairFst z)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hRow : UnaryFn (fun z : Word => (pairSnd (pairFst z)).length) :=
    UnaryFn.length (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP)
  have hN := SpernerPublicInputValidation.agents_unary.comp hSource
  exact mem_FP_pair hSource ((hRow.mul hN).add UnaryFn.index).mem_FP

def rowEntry (T : ℕ) (z : Word) : ℕ := entryNumber T (rowEntryArgument z)

theorem rowEntry_unary (T : ℕ) : UnaryFn (rowEntry T) :=
  (entryNumber_unary T).comp rowEntryArgument_FP

/-- The maximum ranges over at most input.length+1 cells on every word. -/
def rowMaximum (T : ℕ) (z : Word) : ℕ :=
  (Finset.range (SpernerPublicInputValidation.agents (pairFst z))).sup fun g =>
    rowEntry T (pair z (List.replicate g true))

theorem rowMaximum_unary (T : ℕ) : UnaryFn (rowMaximum T) :=
  (SpernerPublicInputValidation.agents_unary.comp Cobham.fstBlock_mem_FP).bmax
    (rowEntry_unary T)

/-- Pair the original source with the row number of a row-major index. -/
def flatRowArgument (z : Word) : Word :=
  pair (pairFst z)
    (List.replicate ((pairSnd z).length / SpernerPublicInputValidation.agents (pairFst z)) true)

theorem flatRowArgument_FP : flatRowArgument ∈ FP :=
  mem_FP_pair Cobham.fstBlock_mem_FP
    (UnaryFn.index.div
      (SpernerPublicInputValidation.agents_unary.comp Cobham.fstBlock_mem_FP)).mem_FP

def flatEntryWord (T : ℕ) (z : Word) : Word :=
  ratioWord T (entryNumber T z) (rowMaximum T (flatRowArgument z))

theorem flatEntryWord_FP (T : ℕ) : flatEntryWord T ∈ FP :=
  ratioWord_mem_FP T (entryNumber T) (fun z => rowMaximum T (flatRowArgument z))
    (entryNumber_unary T) ((rowMaximum_unary T).comp flatRowArgument_FP)

/-- Retain the literal two existing public dimension fields. -/
def dimensionPrefix (input : Word) : Word :=
  input.take (input.length - (SpernerPublicInputValidation.table input).length)

theorem dimensionPrefix_FP : dimensionPrefix ∈ FP :=
  take_mem_FP id_mem_FP
    ((UnaryFn.length id_mem_FP).sub (UnaryFn.length SpernerPublicInputValidation.table_mem_FP))

def entries (T : ℕ) (input : Word) : Word :=
  (List.range (SpernerPublicInputValidation.agents input *
    SpernerPublicInputValidation.agents input)).flatMap fun k =>
      flatEntryWord T (pair input (List.replicate k true))

theorem entries_FP (T : ℕ) : entries T ∈ FP := by
  apply mem_FP_of_eq (flatMap_range_mem_FP (flatEntryWord_FP T)
    (SpernerPublicInputValidation.agents_unary.mul
      SpernerPublicInputValidation.agents_unary).mem_FP)
  intro input
  simp only [entries, List.length_replicate]

/-- The actual total ordinary-word normalizer. Invalid words have its literal
bounded-loop output; no correctness promise is needed on those words. -/
def normalize (T : ℕ) (input : Word) : Word := dimensionPrefix input ++ entries T input

theorem normalize_FP (T : ℕ) : normalize T ∈ FP :=
  Cobham.appendFn_mem_FP dimensionPrefix_FP (entries_FP T)

end FEBlueprint.NormalizedSourceFromExisting.RawLoop

#print axioms FEBlueprint.NormalizedSourceFromExisting.RawLoop.entryWord_FP
#print axioms FEBlueprint.NormalizedSourceFromExisting.RawLoop.rowMaximum_unary
#print axioms FEBlueprint.NormalizedSourceFromExisting.RawLoop.flatEntryWord_FP
#print axioms FEBlueprint.NormalizedSourceFromExisting.RawLoop.normalize_FP
