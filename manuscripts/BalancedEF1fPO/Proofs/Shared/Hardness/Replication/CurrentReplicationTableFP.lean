import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentHardnessPrograms
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.NormalizedSourceFromExistingInputAgreement
import Complexitylib.Classes.P.Range
import Mathlib.Data.List.OfFn

/-!
# The actual native repeated-table loop

Visit the n² source entries in row-major order and repeat each entry Q times.
This is exactly the paper's labeled-copy order, using the existing ordinary
rational entry codec. Both loops use the existing certified FP range compiler;
there is no handwritten RAM loop, new parser, or new clock model.

The fixed-polynomial ceiling's unary running-time certificate is the remaining
arithmetic child of the FP theorem. The goods agreement itself is proved here
from the shared exact ordinary-input access theorems. The transform parameter
allows the same loop to serve chores once its q ↦ q-2 field worker is supplied.
-/

set_option autoImplicit false

namespace FEBlueprint.CurrentExactHardness.CopyTable

open FairDivision.FE Complexity
open SpernerPublicInputValidation SpernerCanonicalStreamFP

abbrev Word := List Bool

/-- Read the indexed ordinary entry and apply the chosen sign's field worker. -/
def entry (transform : Word → Word) (z : Word) : Word :=
  transform (entryPrefix (indexedSuffix z))

theorem entry_mem_FP {transform : Word → Word} (hTransform : transform ∈ FP) :
    entry transform ∈ FP :=
  mem_FP_comp (mem_FP_comp indexedSuffix_mem_FP entryPrefix_mem_FP) hTransform

namespace ByQuota

/-- The copy loop preserves the literal word for this one source entry. -/
def repeatedEntry (quota : ℕ → ℕ) (transform : Word → Word) (z : Word) : Word :=
  (List.range (quota (agents (_root_.Complexity.pairFst z)))).flatMap
    (fun _ => entry transform z)

theorem repeatedEntry_mem_FP (quota : ℕ → ℕ) {transform : Word → Word}
    (hTransform : transform ∈ FP)
    (hCopies : UnaryFn (fun input => quota (agents input))) :
    repeatedEntry quota transform ∈ FP := by
  have hRule : (fun z : Word => entry transform (_root_.Complexity.pairFst z)) ∈ FP :=
    mem_FP_comp (f := _root_.Complexity.pairFst) (g := entry transform)
      Cobham.fstBlock_mem_FP (entry_mem_FP hTransform)
  apply mem_FP_of_eq (flatMap_range_mem_FP hRule hCopies.lift)
  intro z
  simp only [repeatedEntry, List.length_replicate, _root_.Complexity.pairFst_pair]

/-- The source-entry loop followed by the Q-copy loop. No table entry is
parsed or recomputed a second way. -/
def body (quota : ℕ → ℕ) (transform : Word → Word) (input : Word) : Word :=
  (List.range (count input)).flatMap fun k =>
    repeatedEntry quota transform (_root_.Complexity.pair input (List.replicate k true))

theorem body_mem_FP (quota : ℕ → ℕ) {transform : Word → Word}
    (hTransform : transform ∈ FP)
    (hCopies : UnaryFn (fun input => quota (agents input))) :
    body quota transform ∈ FP := by
  apply mem_FP_of_eq
    (flatMap_range_mem_FP (repeatedEntry_mem_FP quota hTransform hCopies) count_unary)
  intro input
  simp only [body, List.length_replicate]

end ByQuota

/-- Main-paper specialization to the quota dictated by its source tolerance. -/
abbrev repeatedEntry (f : Polynomial ℚ) := ByQuota.repeatedEntry (copies f)
abbrev repeatedEntry_mem_FP (f : Polynomial ℚ) := @ByQuota.repeatedEntry_mem_FP (copies f)
abbrev body (f : Polynomial ℚ) := ByQuota.body (copies f)
abbrev body_mem_FP (f : Polynomial ℚ) := @ByQuota.body_mem_FP (copies f)

/-- Exact physical copy order: source row-major entries, each followed by
its Q labeled copies. This also holds for Q=0. -/
theorem copied_entries {n Q : ℕ} (u : Fin n → Fin n → ℚ) :
    rationalTableEntries
      (fun (i : Fin n) (h : Fin (n * Q)) => u i (finProdFinEquiv.symm h).1) =
      (rationalTableEntries u).flatMap (fun q => List.replicate Q q) := by
  have hIndex (g : Fin n) (c : Fin Q) (h : g.val * Q + c.val < n * Q) :
      (finProdFinEquiv.symm (⟨g.val * Q + c.val, h⟩ : Fin (n * Q))).1 = g := by
    have hPair : (⟨g.val * Q + c.val, h⟩ : Fin (n * Q)) =
        finProdFinEquiv (g, c) := by
      apply Fin.ext
      simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
    rw [hPair, Equiv.symm_apply_apply]
  unfold rationalTableEntries
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.ofFn_mul]
  simp only [hIndex, List.ofFn_const]
  rw [List.flatMap, List.map_ofFn]
  rfl

/-- The same identity after writing each existing ordinary rational code. -/
theorem copied_bits {n Q : ℕ} (u : Fin n → Fin n → ℚ) :
    rationalTableBits
      (fun (i : Fin n) (h : Fin (n * Q)) => u i (finProdFinEquiv.symm h).1) =
      (rationalTableEntries u).flatMap fun q =>
        (List.range Q).flatMap (fun _ => rationalEntryBits q) := by
  rw [rationalTableBits_eq_entriesBits, copied_entries]
  unfold rationalEntriesBits
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro q hq
  simp [List.flatMap]

/-- The exact rational table obtained by repeating each column the prescribed number of times. -/
theorem ByQuota.body_on_table (quota : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) :
    ByQuota.body quota id (rationalInstanceBits u) =
      rationalTableBits (fun (i : Fin n) (h : Fin (n * quota n)) => u i (finProdFinEquiv.symm h).1) := by
  obtain ⟨hAgents, hItems⟩ :=
    NativeTableInputAgreement.agents_items_on_table hn hn u
  have hCount : count (rationalInstanceBits u) = n * n := by
    unfold count
    rw [hAgents, hItems]
  have hRange : List.range (n * n) = (List.finRange (n * n)).map Fin.val := by
    apply List.ext_getElem <;> simp
  unfold ByQuota.body ByQuota.repeatedEntry entry
  simp only [_root_.Complexity.pairFst_pair, hAgents, hCount, id_eq]
  rw [hRange, List.flatMap_map]
  simp only [NativeTableInputAgreement.indexed_entry_on_table]
  rw [copied_bits, rationalTableEntries_eq_ofFn, List.ofFn_eq_map, List.flatMap_map]
  rfl

/-- The unshifted worker emits exactly the table of the manuscript goods
instance. Only the ordinary two dimension fields remain to be prefixed. -/
theorem goods_body_on_source (f : Polynomial ℚ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) :
    body f id (rationalInstanceBits u) =
      rationalTableBits (replicatedInstance f .goods hn u).values := by
  simpa [replicatedInstance, shift] using ByQuota.body_on_table (copies f) hn u

end FEBlueprint.CurrentExactHardness.CopyTable

#print axioms FEBlueprint.CurrentExactHardness.CopyTable.body_mem_FP
#print axioms FEBlueprint.CurrentExactHardness.CopyTable.copied_entries
#print axioms FEBlueprint.CurrentExactHardness.CopyTable.goods_body_on_source
