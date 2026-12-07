import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicInputStreamFP
import ArithmeticPrograms.Rational.RationalTableReconstruction
import ArithmeticPrograms.Rational.RationalTableFlatValues
import ArithmeticPrograms.Rational.RationalTableEntryCountBits

/-!
# Shared exact ordinary-table input access

These semantic agreements are shared by the replication and normalization
workers. They use the existing public ordinary codec, capped dimension
readers, entry-boundary scan and row-major Fin product equivalence. No new
reader, codec or assumption of rational arithmetic runtime is introduced.
-/

set_option autoImplicit false

namespace FEBlueprint.NativeTableInputAgreement

open FairDivision.FE
open SpernerPublicInputValidation SpernerCanonicalStreamFP

/-- Both literal dimension fields are skipped, leaving the original table. -/
theorem table_on_source {n m : ℕ} (u : Fin n → Fin m → ℚ) :
    table (rationalInstanceBits u) = rationalTableBits u := by
  simp only [table, rationalInstanceBits, List.append_assoc,
    Hardness.PublicNaturalFieldFP.skip_encoded]

/-- On a positive rectangular table the explicit entries pay for both
indices, so the existing input-length dimension caps do not bind. -/
theorem agents_items_on_table {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (u : Fin n → Fin m → ℚ) :
    agents (rationalInstanceBits u) = n ∧ items (rationalInstanceBits u) = m := by
  have hTable : n * m ≤ (rationalTableBits u).length :=
    SpernerRawGridDirectStreamWordBound.table_count_le_bits u
  have hWhole : (rationalTableBits u).length ≤ (rationalInstanceBits u).length := by
    simp only [rationalInstanceBits, List.length_append]
    omega
  have hnProduct : n ≤ n * m := Nat.le_mul_of_pos_right n hm
  have hmProduct : m ≤ n * m := Nat.le_mul_of_pos_left m hn
  have hnCap : n ≤ cap (rationalInstanceBits u) := by
    unfold cap
    omega
  have hmCap : m ≤ cap (rationalInstanceBits u) := by
    unfold cap
    omega
  have hN : decodeLengthPrefixedNatPrefix (rationalInstanceBits u) =
      some (n, lengthPrefixedNatBits m ++ rationalTableBits u) := by
    simpa only [rationalInstanceBits, List.append_assoc] using
      decodeLengthPrefixedNatPrefix_append n (lengthPrefixedNatBits m ++ rationalTableBits u)
  have hM : decodeLengthPrefixedNatPrefix
      (Hardness.PublicNaturalFieldFP.skip (rationalInstanceBits u)) =
      some (m, rationalTableBits u) := by
    simpa only [rationalInstanceBits, List.append_assoc,
      Hardness.PublicNaturalFieldFP.skip_encoded] using
      decodeLengthPrefixedNatPrefix_append m (rationalTableBits u)
  constructor
  · change Hardness.PublicNaturalFieldFP.readCapped cap id (rationalInstanceBits u) = n
    rw [Hardness.PublicNaturalFieldFP.readCapped_success cap id
      (rationalInstanceBits u) n (lengthPrefixedNatBits m ++ rationalTableBits u) hN]
    exact min_eq_left hnCap
  · change Hardness.PublicNaturalFieldFP.readCapped cap Hardness.PublicNaturalFieldFP.skip
      (rationalInstanceBits u) = m
    rw [Hardness.PublicNaturalFieldFP.readCapped_success cap Hardness.PublicNaturalFieldFP.skip
      (rationalInstanceBits u) m (rationalTableBits u) hM]
    exact min_eq_left hmCap

/-- A canonical ordinary rational is consumed exactly, retaining its suffix. -/
theorem split_entry (q : ℚ) (tail : List Bool) :
    entrySkip (rationalEntryBits q ++ tail) = tail ∧
      entryPrefix (rationalEntryBits q ++ tail) = rationalEntryBits q := by
  have hParse : parseRationalEntryPrefix (rationalEntryBits q ++ tail) =
      some (rationalBinaryEncoding.encode q, tail) := by
    simpa only [rationalEntryBits, List.append_assoc, List.singleton_append] using
      parseRationalEntryPrefix_symbols (rationalBinaryEncoding.encode q) tail
  simpa only [Hardness.HZTaggedEntryLoopRAM.framedEntryBits, rationalEntryBits] using
    entrySplit_of_parse (rationalEntryBits q ++ tail) (rationalBinaryEncoding.encode q) tail hParse

/-- The native repeated boundary skip reaches exactly the indexed entry. -/
theorem prefix_after_entries (qs : List ℚ) (k : ℕ) (hk : k < qs.length) :
    entryPrefix (entrySkip^[k] (rationalEntriesBits qs)) = rationalEntryBits qs[k] := by
  induction qs generalizing k with
  | nil => simp at hk
  | cons q qs ih =>
      cases k with
      | zero =>
          simpa only [Function.iterate_zero_apply, rationalEntriesBits,
            List.flatMap_cons, List.getElem_cons_zero] using (split_entry q (rationalEntriesBits qs)).2
      | succ k =>
          have hk' : k < qs.length := Nat.lt_of_succ_lt_succ hk
          rw [Function.iterate_succ_apply]
          change entryPrefix (entrySkip^[k]
            (entrySkip (rationalEntryBits q ++ rationalEntriesBits qs))) = rationalEntryBits (qs[k]'hk')
          rw [(split_entry q (rationalEntriesBits qs)).1]
          exact ih k hk'

/-- Exact common row-major entry API used by both computational branches. -/
theorem indexed_entry_on_table {n m : ℕ} (u : Fin n → Fin m → ℚ) (k : Fin (n * m)) :
    entryPrefix (indexedSuffix
      (_root_.Complexity.pair (rationalInstanceBits u) (List.replicate k.val true))) =
      rationalEntryBits (fixedAgentFlatRationalValues u k) := by
  rw [indexedSuffix_pair, advance_eq, table_on_source, rationalTableBits_eq_entriesBits]
  have hk : k.val < (rationalTableEntries u).length := by
    simpa only [rationalTableEntries_length] using k.isLt
  have hEntry := prefix_after_entries (rationalTableEntries u) k.val hk
  simpa only [rationalTableEntries_eq_ofFn, List.getElem_ofFn,
    fixedAgentFlatRationalValues] using hEntry

end FEBlueprint.NativeTableInputAgreement

#print axioms FEBlueprint.NativeTableInputAgreement.table_on_source
#print axioms FEBlueprint.NativeTableInputAgreement.agents_items_on_table
#print axioms FEBlueprint.NativeTableInputAgreement.indexed_entry_on_table
