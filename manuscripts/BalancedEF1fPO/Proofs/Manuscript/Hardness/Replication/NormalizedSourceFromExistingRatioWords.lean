import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingLookup
import ArithmeticPrograms.Rational.RationalTableBitstream
import Mathlib.Data.List.Basic

/-!
# Exact constant-word ratios for the fixed old source alphabet

For fixed T the runtime numerator and row maximum are bounded by 4*T.
This actual FP function emits the existing canonical rational entry word
by a fixed finite lookup. Runtime rational division and gcd are unnecessary:
the ratios in the fixed lookup are part of the program's constant data.
The key uses existing Complexitylib pairing and unary numbers internally;
the emitted public entry uses unchanged rationalEntryBits.
-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedSourceFromExisting

open Complexity FairDivision.FE

abbrev ratioKey (a b : ℕ) : List Bool :=
  pair (List.replicate a true) (List.replicate b true)

def ratioKeys (T : ℕ) : List (List Bool) :=
  (List.range (4 * T + 1)).flatMap fun a =>
    (List.range (4 * T + 1)).map fun b => ratioKey a b

def ratioRules (T : ℕ) : List ((List Bool) × (List Bool)) :=
  (ratioKeys T).map fun key =>
    (key, rationalEntryBits (((pairFst key).length : ℚ) / ((pairSnd key).length : ℚ)))

def ratioWord (T a b : ℕ) : List Bool :=
  ((ratioRules T).lookup (ratioKey a b)).getD []

/-- Every bounded integer pair emits exactly the ordinary reduced-rational
entry, using Mathlib's lookup_graph for native association lists. -/
theorem ratioWord_eq (T a b : ℕ) (ha : a ≤ 4 * T) (hb : b ≤ 4 * T) :
    ratioWord T a b = rationalEntryBits ((a : ℚ) / (b : ℚ)) := by
  have hMem : ratioKey a b ∈ ratioKeys T := by
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), rfl⟩
  unfold ratioWord ratioRules
  rw [List.lookup_graph _ hMem]
  simp only [ratioKey, pairFst_pair, pairSnd_pair, List.length_replicate, Option.getD_some]

/-- The bounded ratio emitter is an actual FP operation after any two
polynomial-time unary integer readers. T is fixed before runtime input. -/
theorem ratioWord_mem_FP (T : ℕ) (a b : List Bool → ℕ)
    (ha : UnaryFn a) (hb : UnaryFn b) :
    (fun input => ratioWord T (a input) (b input)) ∈ FP :=
  mem_FP_comp (mem_FP_pair ha.mem_FP hb.mem_FP) (fixed_word_lookup_mem_FP (ratioRules T))

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.ratioWord_eq
#print axioms FEBlueprint.NormalizedSourceFromExisting.ratioWord_mem_FP
