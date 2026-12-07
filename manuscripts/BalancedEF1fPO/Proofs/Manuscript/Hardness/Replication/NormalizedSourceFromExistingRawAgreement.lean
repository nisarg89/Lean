import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingRawLoop
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.NormalizedSourceFromExistingInputAgreement
import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingScaling

/-!
# Exact semantic agreement of the bounded row-normalization program

The input is an ordinary square table of bounded nonnegative integers. Its
finite lookup values, bounded row maximum and emitted constant ratio words
are identified with the already defined rational row normalization. All
real Pareto/fairness invariance remains in the earlier mathematical owner.
-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedSourceFromExisting.RawAgreement

open FairDivision.FE
open FEBlueprint.NativeTableInputAgreement
open FEBlueprint.NormalizedSourceFromExisting

abbrev naturalValues {n : ℕ} (a : Fin n → Fin n → ℕ) : Fin n → Fin n → ℚ :=
  fun i g => (a i g : ℚ)

abbrev flatNatural {n : ℕ} (a : Fin n → Fin n → ℕ) (k : Fin (n * n)) : ℕ :=
  a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def naturalMaximum {n : ℕ} (a : Fin n → Fin n → ℕ) (i : Fin n) : ℕ :=
  Finset.univ.sup (a i)

theorem naturalMaximum_le {n : ℕ} (T : ℕ) (a : Fin n → Fin n → ℕ)
    (ha : ∀ i g, a i g ≤ 4 * T) (i : Fin n) : naturalMaximum a i ≤ 4 * T :=
  Finset.sup_le (fun g _ => ha i g)

theorem entryNumber_on_natural_table {n : ℕ} (T : ℕ)
    (a : Fin n → Fin n → ℕ) (ha : ∀ i g, a i g ≤ 4 * T) (k : Fin (n * n)) :
    RawLoop.entryNumber T (_root_.Complexity.pair
      (rationalInstanceBits (naturalValues a)) (List.replicate k.val true)) = flatNatural a k := by
  unfold RawLoop.entryNumber RawLoop.entryWord
  rw [indexed_entry_on_table]
  change integerEntryNumber T (rationalEntryBits ((flatNatural a k : ℕ) : ℚ)) = flatNatural a k
  exact integerEntryNumber_eq T _ (ha _ _)

theorem rowEntry_on_natural_table {n : ℕ} (T : ℕ) (hn : 0 < n)
    (a : Fin n → Fin n → ℕ) (ha : ∀ i g, a i g ≤ 4 * T) (i g : Fin n) :
    RawLoop.rowEntry T (_root_.Complexity.pair
      (_root_.Complexity.pair (rationalInstanceBits (naturalValues a)) (List.replicate i.val true))
      (List.replicate g.val true)) = a i g := by
  let k : Fin (n * n) := finProdFinEquiv (i, g)
  have hAddr : i.val * n + g.val = k.val := by
    change i.val * n + g.val = g.val + n * i.val
    ac_rfl
  have hN := (agents_items_on_table hn hn (naturalValues a)).1
  have hEntry := entryNumber_on_natural_table T a ha k
  simpa only [RawLoop.rowEntry, RawLoop.rowEntryArgument,
    _root_.Complexity.pairFst_pair, _root_.Complexity.pairSnd_pair,
    List.length_replicate, hN, hAddr, flatNatural, k, Equiv.symm_apply_apply] using hEntry

theorem rowMaximum_on_natural_table {n : ℕ} (T : ℕ) (hn : 0 < n)
    (a : Fin n → Fin n → ℕ) (ha : ∀ i g, a i g ≤ 4 * T) (i : Fin n) :
    RawLoop.rowMaximum T (_root_.Complexity.pair
      (rationalInstanceBits (naturalValues a)) (List.replicate i.val true)) = naturalMaximum a i := by
  have hN := (agents_items_on_table hn hn (naturalValues a)).1
  unfold RawLoop.rowMaximum
  simp only [_root_.Complexity.pairFst_pair, hN]
  apply le_antisymm
  · apply Finset.sup_le
    intro g hg
    have hgBound : g < n := Finset.mem_range.mp hg
    rw [rowEntry_on_natural_table T hn a ha i ⟨g, hgBound⟩]
    exact Finset.le_sup (Finset.mem_univ (⟨g, hgBound⟩ : Fin n))
  · change (Finset.univ.sup (a i)) ≤ _
    apply Finset.sup_le
    intro g _
    have hLe := Finset.le_sup (f := fun j => RawLoop.rowEntry T
      (_root_.Complexity.pair
        (_root_.Complexity.pair (rationalInstanceBits (naturalValues a)) (List.replicate i.val true))
        (List.replicate j true))) (Finset.mem_range.mpr g.isLt)
    simpa only [rowEntry_on_natural_table T hn a ha i g] using hLe

/-- The native rational row maximum is the cast of the finite natural maximum. -/
theorem rationalMaximum_eq {n : ℕ} (hn : 0 < n)
    (a : Fin n → Fin n → ℕ) (i : Fin n) :
    FEBlueprint.NormalizedSourceFromExisting.rowMaximum hn (naturalValues a) i =
      (naturalMaximum a i : ℚ) := by
  apply le_antisymm
  · obtain ⟨g, hg⟩ := rowMaximum_attained hn (naturalValues a) i
    rw [← hg]
    change (a i g : ℚ) ≤ (naturalMaximum a i : ℚ)
    exact_mod_cast (Finset.le_sup (f := a i) (Finset.mem_univ g))
  · obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (a i)
    change ((Finset.univ.sup (a i) : ℕ) : ℚ) ≤ _
    rw [hg]
    exact le_rowMaximum hn (naturalValues a) i g

theorem normalized_natural_entry {n : ℕ} (hn : 0 < n)
    (a : Fin n → Fin n → ℕ) (i g : Fin n) :
    normalizedTable hn (naturalValues a) i g = (a i g : ℚ) / (naturalMaximum a i : ℚ) := by
  unfold normalizedTable rowScale
  rw [rationalMaximum_eq hn a i]
  by_cases h : (naturalMaximum a i : ℚ) = 0
  · have hNat : naturalMaximum a i = 0 := by exact_mod_cast h
    have hLe : a i g ≤ naturalMaximum a i := Finset.le_sup (Finset.mem_univ g)
    have hZero : a i g = 0 := by omega
    simp only [h, if_pos, naturalValues, hZero, Nat.cast_zero, mul_zero, zero_div]
  · simp only [h, if_false, naturalValues, div_eq_mul_inv, mul_comm]

theorem flatEntryWord_on_natural_table {n : ℕ} (T : ℕ) (hn : 0 < n)
    (a : Fin n → Fin n → ℕ) (ha : ∀ i g, a i g ≤ 4 * T) (k : Fin (n * n)) :
    RawLoop.flatEntryWord T (_root_.Complexity.pair
      (rationalInstanceBits (naturalValues a)) (List.replicate k.val true)) =
      rationalEntryBits (fixedAgentFlatRationalValues (normalizedTable hn (naturalValues a)) k) := by
  let i := (finProdFinEquiv.symm k).1
  let g := (finProdFinEquiv.symm k).2
  have hRow : i.val = k.val / n := rfl
  have hN := (agents_items_on_table hn hn (naturalValues a)).1
  unfold RawLoop.flatEntryWord RawLoop.flatRowArgument
  simp only [_root_.Complexity.pairFst_pair, _root_.Complexity.pairSnd_pair,
    List.length_replicate, hN]
  rw [← hRow, rowMaximum_on_natural_table T hn a ha i,
    entryNumber_on_natural_table T a ha k]
  rw [ratioWord_eq T (flatNatural a k) (naturalMaximum a i) (ha _ _)
    (naturalMaximum_le T a ha i)]
  congr 1
  exact (normalized_natural_entry hn a i g).symm

theorem dimensionPrefix_on_table {n m : ℕ} (u : Fin n → Fin m → ℚ) :
    RawLoop.dimensionPrefix (rationalInstanceBits u) =
      lengthPrefixedNatBits n ++ lengthPrefixedNatBits m := by
  unfold RawLoop.dimensionPrefix
  rw [table_on_source]
  have hSource : rationalInstanceBits u =
      (lengthPrefixedNatBits n ++ lengthPrefixedNatBits m) ++ rationalTableBits u := by
    simp only [rationalInstanceBits, List.append_assoc]
  rw [hSource, List.length_append, Nat.add_sub_cancel_right]
  exact List.take_left

theorem normalize_on_natural_table {n : ℕ} (T : ℕ) (hn : 0 < n)
    (a : Fin n → Fin n → ℕ) (ha : ∀ i g, a i g ≤ 4 * T) :
    RawLoop.normalize T (rationalInstanceBits (naturalValues a)) =
      rationalInstanceBits (normalizedTable hn (naturalValues a)) := by
  have hEntries : RawLoop.entries T (rationalInstanceBits (naturalValues a)) =
      rationalTableBits (normalizedTable hn (naturalValues a)) := by
    unfold RawLoop.entries
    rw [(agents_items_on_table hn hn (naturalValues a)).1]
    have hRange : List.range (n * n) = (List.finRange (n * n)).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hRange, List.flatMap_map]
    rw [rationalTableBits_eq_entriesBits, rationalTableEntries_eq_ofFn,
      rationalEntriesBits, List.ofFn_eq_map, List.flatMap_map]
    apply List.flatMap_congr
    intro k _
    exact flatEntryWord_on_natural_table T hn a ha k
  change RawLoop.dimensionPrefix (rationalInstanceBits (naturalValues a)) ++
      RawLoop.entries T (rationalInstanceBits (naturalValues a)) =
    (lengthPrefixedNatBits n ++ lengthPrefixedNatBits n) ++
      rationalTableBits (normalizedTable hn (naturalValues a))
  rw [dimensionPrefix_on_table, hEntries]

end FEBlueprint.NormalizedSourceFromExisting.RawAgreement

#print axioms FEBlueprint.NormalizedSourceFromExisting.RawAgreement.entryNumber_on_natural_table
#print axioms FEBlueprint.NormalizedSourceFromExisting.RawAgreement.rowMaximum_on_natural_table
#print axioms FEBlueprint.NormalizedSourceFromExisting.RawAgreement.normalize_on_natural_table
