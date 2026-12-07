import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingLookup
import ArithmeticPrograms.Rational.RationalEntryStream

/-!
# Exact q-2 on the actual fixed source alphabet

The promised old producer uses fixed-T integer entries. Its normalization
therefore has a fixed finite rational ratio alphabet, selected BEFORE every
input. On that alphabet, the paper's literal q-2 operation is a fixed native
word lookup. This avoids requiring an arbitrary-rational arithmetic worker
that the actual promised reduction never calls.

The alphabet is an explicit finite parameter here; the separate source
invariant supplies ratioAlphabet T and proves every actual output entry is
in it. The ordinary rational codec and the arithmetic output q-2 are exact.
The semantic decoder below is used ONLY to populate fixed program constants;
its runtime is not assumed polynomial or charged as a primitive operation.
-/

set_option autoImplicit false

namespace FEBlueprint.CurrentExactHardness.ChoresEntry

open FairDivision.FE Complexity
open FEBlueprint.NormalizedSourceFromExisting

abbrev Word := List Bool

/-- Compile-time output constant for a fixed ordinary entry word. -/
def shiftedConstant (key : Word) : Word :=
  match decodeRationalEntryPrefix key with
  | none => []
  | some (q, _) => rationalEntryBits (q - 2)

def keys (alphabet : List ℚ) : List Word := alphabet.map rationalEntryBits

def rules (alphabet : List ℚ) : List (Word × Word) :=
  (keys alphabet).map fun key => (key, shiftedConstant key)

/-- The actual total native word worker, with arbitrary off-alphabet fallback. -/
def shift (alphabet : List ℚ) (input : Word) : Word :=
  ((rules alphabet).lookup input).getD []

theorem shift_mem_FP (alphabet : List ℚ) : shift alphabet ∈ FP :=
  fixed_word_lookup_mem_FP (rules alphabet)

/-- Every promised entry is shifted by EXACTLY two, in the same canonical
ordinary rational entry encoding. Duplicate ratio values need no uniqueness
argument: identical keys receive the same compile-time output. -/
theorem shift_on_entry (alphabet : List ℚ) (q : ℚ) (hq : q ∈ alphabet) :
    shift alphabet (rationalEntryBits q) = rationalEntryBits (q - 2) := by
  have hKey : rationalEntryBits q ∈ keys alphabet :=
    List.mem_map_of_mem (f := rationalEntryBits) hq
  have hDecode : decodeRationalEntryPrefix (rationalEntryBits q) = some (q, []) := by
    simpa only [List.append_nil] using decodeRationalEntryPrefix_append q []
  unfold shift rules
  rw [List.lookup_graph _ hKey]
  simp only [shiftedConstant, hDecode, Option.getD_some]

end FEBlueprint.CurrentExactHardness.ChoresEntry

#print axioms FEBlueprint.CurrentExactHardness.ChoresEntry.shift_mem_FP
#print axioms FEBlueprint.CurrentExactHardness.ChoresEntry.shift_on_entry
