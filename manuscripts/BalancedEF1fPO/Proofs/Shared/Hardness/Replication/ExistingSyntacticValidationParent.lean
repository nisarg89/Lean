import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExistingCanonicalEntryParent
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExistingInputValidationParent
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicInputStreamFP
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicAllocationRelation
import ArithmeticPrograms.Rational.RationalTableEntryCountBits

/-!
# Existing complete input-validator argument, conditioned only on its entry normalizer

All capped dimensions, streaming functions, ordinary source codecs and decoder
are the native definitions. The existing syntactic test and its complete
range proof are retained. Only the native rational-entry normalizer's FP
certificate and literal all-word equation remain explicit child endpoints.
-/

set_option autoImplicit false

namespace FEBlueprint.ExistingSyntacticValidationParent

open Complexity Complexity.Tactic.PolyTime
open FairDivision.FE FairDivision.Optimization
open FairDivision.FE.SpernerPublicInputValidation
open FairDivision.FE.SpernerCanonicalStreamFP FairDivision.FE.Hardness

abbrev Word := List Bool

abbrev EntryChildren := ExistingCanonicalEntryParent.Children

def EntriesCanonical (children : EntryChildren) (k : ℕ) (bits : Word) : Prop :=
  (∀ j < k, ExistingCanonicalEntryParent.CanonicalEntry children (entrySkip^[j] bits)) ∧ entrySkip^[k] bits = []

def syntactic (children : EntryChildren) (input : Word) : Prop :=
  CanonicalField input ∧
  CanonicalField (PublicNaturalFieldFP.skip input) ∧
  PublicNaturalFieldFP.body input ≠ [] ∧
  count input ≤ input.length ∧
  EntriesCanonical children (count input) (table input)

noncomputable instance (children : EntryChildren) : DecidablePred (syntactic children) := Classical.decPred _

/-- Actual FP evidence, obtained from bounded string operations and the
all-word exact rational-entry normalizer. -/
theorem syntactic_pred (children : EntryChildren) : FPPred (syntactic children) := by
  have hEntries := FPWordPredicates.allRange count_unary
    ((ExistingCanonicalEntryParent.canonicalEntry_pred children).comp indexedSuffix_mem_FP)
  have hEnd := FPPred.eq (UnaryFn.length finalSuffix_mem_FP) (UnaryFn.const 0)
  have hFields := canonicalField_pred.and
    (canonicalField_pred.comp PublicNaturalFieldFP.skip_mem_FP)
  have hPositive := (FPPred.eq (UnaryFn.length PublicNaturalFieldFP.body_mem_FP)
    (UnaryFn.const 0)).not
  apply (hFields.and (hPositive.and
    ((FPPred.le count_unary (UnaryFn.length id_mem_FP)).and (hEntries.and hEnd)))).of_iff
  intro input
  simp only [syntactic,EntriesCanonical,indexedSuffix_pair,advance_eq,
    finalSuffix_eq,List.length_eq_zero_iff]
  tauto

private theorem entries_succ (children : EntryChildren) (k : ℕ) (bits : Word) :
    EntriesCanonical children (k+1) bits ↔ ExistingCanonicalEntryParent.CanonicalEntry children bits ∧ EntriesCanonical children k (entrySkip bits) := by
  simp only [EntriesCanonical]
  constructor
  · rintro ⟨h,hEnd⟩
    refine ⟨by simpa using h 0 (by omega), ?_, ?_⟩
    · intro j hj
      simpa [Function.iterate_succ_apply] using h (j+1) (by omega)
    · simpa [Function.iterate_succ_apply] using hEnd
  · rintro ⟨hFirst,⟨h,hEnd⟩⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simpa using hFirst
      | succ j => simpa [Function.iterate_succ_apply] using h j (by omega)
    · simpa [Function.iterate_succ_apply] using hEnd

/-- Canonical stream acceptance recognizes exactly concatenations of the
requested number of reduced-rational entry words. -/
theorem entries_iff (children : EntryChildren) (k : ℕ) (bits : Word) :
    EntriesCanonical children k bits ↔
      ∃ qs : List ℚ, qs.length = k ∧ bits = rationalEntriesBits qs := by
  induction k generalizing bits with
  | zero => simp [EntriesCanonical,rationalEntriesBits]
  | succ k ih =>
      rw [entries_succ children, ExistingCanonicalEntryParent.canonicalEntry_iff children, ih]
      constructor
      · rintro ⟨⟨q,hq⟩,qs,hLen,hTail⟩
        exact ⟨q::qs,by simp [hLen],by simpa [rationalEntriesBits,hTail] using hq⟩
      · rintro ⟨qs,hLen,hBits⟩
        cases qs with
        | nil => simp at hLen
        | cons q qs =>
            have hParse := decodeRationalEntryPrefix_append q (rationalEntriesBits qs)
            have hBits' : bits = rationalEntryBits q ++ rationalEntriesBits qs := by
              simpa only [rationalEntriesBits, List.flatMap_cons] using hBits
            rw [← hBits'] at hParse
            rw [decodeRationalEntryPrefix_direct] at hParse
            cases hp : parseRationalEntryPrefix bits with
            | none => simp [hp] at hParse
            | some parsed =>
                rcases parsed with ⟨symbols,tail⟩
                have hTail : tail = rationalEntriesBits qs := by
                  simpa [hp] using congrArg (Option.map Prod.snd) hParse
                have hSkip := (entrySplit_of_parse bits symbols tail hp).1
                exact ⟨⟨q,by simpa [rationalEntriesBits,hSkip,hTail] using hBits⟩,
                  qs,by simpa using hLen,by simpa [hSkip,hTail]⟩

private theorem reconstructed_entries (n m : ℕ) (qs : List ℚ)
    (hLen : qs.length = n*m) :
    rationalTableEntries (tableOfEntries n m qs) = qs := by
  rw [rationalTableEntries_eq_ofFn]
  apply List.ext_getElem
  · simpa using hLen.symm
  · intro i hi hj
    simp only [List.getElem_ofFn, tableOfEntries, Prod.mk.eta, Equiv.apply_symm_apply]
    exact List.getD_eq_getElem _ _ hj

private theorem min_product_below {n m K : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hK : 0 < K) (hCount : min n K * min m K < K) : n < K ∧ m < K := by
  have hN : min n K < K :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (lt_min hm hK)) hCount
  have hM : min m K < K :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (lt_min hn hK)) hCount
  exact ⟨(min_lt_iff.mp hN).resolve_right (Nat.lt_irrefl K),
    (min_lt_iff.mp hM).resolve_right (Nat.lt_irrefl K)⟩

/-- The syntactic validator's range is precisely the positive-agent
canonical rectangular valuation files. -/
theorem syntactic_iff_source (children : EntryChildren) (input : Word) :
    syntactic children input ↔ ∃ a : SpernerPublicAllocationRelation.Instance,
      SpernerPublicAllocationRelation.source a = input := by
  constructor
  · rintro ⟨hN,hM,hPos,hCount,hEntries⟩
    obtain ⟨n,hN⟩ := canonicalField_iff input |>.mp hN
    obtain ⟨m,hM⟩ := canonicalField_iff (PublicNaturalFieldFP.skip input) |>.mp hM
    have hReadN : decodeLengthPrefixedNatPrefix input =
        some (n,PublicNaturalFieldFP.skip input) := by
      calc
        _ = decodeLengthPrefixedNatPrefix
            (lengthPrefixedNatBits n ++ PublicNaturalFieldFP.skip input) :=
          congrArg decodeLengthPrefixedNatPrefix hN
        _ = some (n, PublicNaturalFieldFP.skip input) :=
          decodeLengthPrefixedNatPrefix_append n _
    have hReadM : decodeLengthPrefixedNatPrefix (PublicNaturalFieldFP.skip input) =
        some (m,table input) := by
      calc
        _ = decodeLengthPrefixedNatPrefix
            (lengthPrefixedNatBits m ++ PublicNaturalFieldFP.skip
              (PublicNaturalFieldFP.skip input)) := congrArg decodeLengthPrefixedNatPrefix hM
        _ = some (m, table input) := decodeLengthPrefixedNatPrefix_append m _
    have hn : 0 < n := by
      have hEncodedBody : PublicNaturalFieldFP.body input = Computability.encodeNat n := calc
        _ = PublicNaturalFieldFP.body
            (lengthPrefixedNatBits n ++ PublicNaturalFieldFP.skip input) :=
          congrArg PublicNaturalFieldFP.body hN
        _ = Computability.encodeNat n := PublicNaturalFieldFP.body_encoded n _
      by_contra hn
      have hn0 : n = 0 := by omega
      rw [hn0, Hardness.encodeNat_eq_bits, Nat.zero_bits] at hEncodedBody
      exact hPos hEncodedBody
    have hCapN := PublicNaturalFieldFP.readCapped_success cap id input n _ hReadN
    have hCapM := PublicNaturalFieldFP.readCapped_success cap PublicNaturalFieldFP.skip input m _ hReadM
    have hCountEq : count input = n * m := by
      by_cases hm : m = 0
      · simp only [count, items, hCapM, hm, Nat.zero_min, Nat.mul_zero]
      · have hc : min n (cap input) * min m (cap input) ≤ input.length := by
          simpa only [count, agents, items, hCapN, hCapM] using hCount
        have hProduct : min n (cap input) * min m (cap input) < cap input :=
          Nat.lt_succ_of_le hc
        obtain ⟨hNC, hMC⟩ := min_product_below hn (Nat.pos_of_ne_zero hm)
          (Nat.succ_pos input.length) hProduct
        have hNMin : min n (cap input) = n := min_eq_left hNC.le
        have hMMin : min m (cap input) = m := min_eq_left hMC.le
        simp only [count, agents, items, hCapN, hCapM, hNMin, hMMin]
    obtain ⟨qs,hLen,hBits⟩ := entries_iff children _ _ |>.mp hEntries
    let v := tableOfEntries n m qs
    refine ⟨⟨n,m,hn,v⟩, ?_⟩
    have hTable : rationalTableBits v = table input := by
      rw [rationalTableBits_eq_entriesBits,reconstructed_entries n m qs (hLen.trans hCountEq)]
      exact hBits.symm
    change lengthPrefixedNatBits n ++ lengthPrefixedNatBits m ++ rationalTableBits v = input
    calc
      _ = lengthPrefixedNatBits n ++ (lengthPrefixedNatBits m ++ table input) := by
        rw [hTable, List.append_assoc]
      _ = lengthPrefixedNatBits n ++ PublicNaturalFieldFP.skip input :=
        congrArg (fun tail => lengthPrefixedNatBits n ++ tail) hM.symm
      _ = input := hN.symm
  · rintro ⟨a, ha⟩
    rw [← ha]
    change syntactic children (rationalInstanceBits a.values)
    have hN : decodeLengthPrefixedNatPrefix (rationalInstanceBits a.values) =
        some (a.n, lengthPrefixedNatBits a.m ++ rationalTableBits a.values) := by
      simpa only [rationalInstanceBits, List.append_assoc] using
        decodeLengthPrefixedNatPrefix_append a.n
          (lengthPrefixedNatBits a.m ++ rationalTableBits a.values)
    have hSkipN : PublicNaturalFieldFP.skip (rationalInstanceBits a.values) =
        lengthPrefixedNatBits a.m ++ rationalTableBits a.values := by
      simp only [rationalInstanceBits, List.append_assoc, PublicNaturalFieldFP.skip_encoded]
    have hM : decodeLengthPrefixedNatPrefix
        (PublicNaturalFieldFP.skip (rationalInstanceBits a.values)) =
        some (a.m, rationalTableBits a.values) := by
      rw [hSkipN]
      exact decodeLengthPrefixedNatPrefix_append a.m _
    have hSkipM : PublicNaturalFieldFP.skip
        (PublicNaturalFieldFP.skip (rationalInstanceBits a.values)) = rationalTableBits a.values := by
      rw [hSkipN, PublicNaturalFieldFP.skip_encoded]
    have hLength := SpernerRawGridDirectStreamWordBound.table_count_le_bits a.values
    have hWhole : (rationalTableBits a.values).length ≤ (rationalInstanceBits a.values).length := by
      simp only [rationalInstanceBits, List.length_append]
      omega
    have hTableBound : a.n * a.m ≤ (rationalInstanceBits a.values).length :=
      hLength.trans hWhole
    have hCapN := PublicNaturalFieldFP.readCapped_success cap id
      (rationalInstanceBits a.values) a.n
      (lengthPrefixedNatBits a.m ++ rationalTableBits a.values) hN
    have hCapM := PublicNaturalFieldFP.readCapped_success cap PublicNaturalFieldFP.skip
      (rationalInstanceBits a.values) a.m (rationalTableBits a.values) hM
    have hCount : count (rationalInstanceBits a.values) = a.n * a.m := by
      rw [count, agents, items, hCapN, hCapM]
      by_cases hm : a.m = 0
      · simp only [hm, Nat.zero_min, Nat.mul_zero]
      · have hnBound : a.n ≤ a.n * a.m := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm)
        have hmBound : a.m ≤ a.n * a.m := Nat.le_mul_of_pos_left _ a.positive
        rw [min_eq_left (by unfold cap; omega : a.n ≤ cap (rationalInstanceBits a.values)),
          min_eq_left (by unfold cap; omega : a.m ≤ cap (rationalInstanceBits a.values))]
    refine ⟨(canonicalField_iff _).mpr ⟨a.n, ?_⟩,
      (canonicalField_iff _).mpr ⟨a.m, ?_⟩, ?_, ?_, ?_⟩
    · calc
        rationalInstanceBits a.values = lengthPrefixedNatBits a.n ++
            (lengthPrefixedNatBits a.m ++ rationalTableBits a.values) := List.append_assoc _ _ _
        _ = lengthPrefixedNatBits a.n ++ PublicNaturalFieldFP.skip (rationalInstanceBits a.values) :=
          congrArg (fun tail => lengthPrefixedNatBits a.n ++ tail) hSkipN.symm
    · rw [hSkipM]
      exact hSkipN
    · have hBody := (PublicNaturalFieldFP.parser_success _ _ _ hN).2
      intro he
      rw [he] at hBody
      change (0 : ℕ) = a.n at hBody
      exact (Nat.ne_of_gt a.positive) hBody.symm
    · rw [hCount]
      exact hTableBound
    · rw [hCount]
      apply (entries_iff children _ _).mpr
      refine ⟨rationalTableEntries a.values, rationalTableEntries_length a.values, ?_⟩
      rw [table, hSkipM, rationalTableBits_eq_entriesBits]

/-- Public API consumed by the final SearchReduction and FNP verifier. -/
theorem valid_pred (children : EntryChildren) : FPPred
    (fun input => (SpernerPublicAllocationRelation.decode input).isSome) := by
  apply (syntactic_pred children).of_iff
  intro input
  rw [syntactic_iff_source children]
  cases h : SpernerPublicAllocationRelation.decode input with
  | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,iff_false]
      exact (SpernerPublicAllocationRelation.decode_eq_none_iff input).mp h
  | some a =>
      simp only [Option.isSome_some,eq_self_iff_true,iff_true]
      exact ⟨a,SpernerPublicAllocationRelation.decode_some_source h⟩


def validator_children (children : EntryChildren) : ExistingInputValidationParent.Children where
  syntactic := syntactic children
  syntactic_pred := syntactic_pred children
  syntactic_iff_source := syntactic_iff_source children

end FEBlueprint.ExistingSyntacticValidationParent

#print axioms FEBlueprint.ExistingSyntacticValidationParent.syntactic_pred
#print axioms FEBlueprint.ExistingSyntacticValidationParent.syntactic_iff_source
#print axioms FEBlueprint.ExistingSyntacticValidationParent.valid_pred
