import BalancedFairDivision.Addendum.Definitions
import BalancedFairDivision.Addendum.PoolExchangeConnectivity

/-! Transport two-interval bundles between bounded items and natural labels. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeBoundedIntervals

open PoolExchangeConnectivity (TwoIntervals)

/-- The bounded item interval has the same natural labels after truncating its upper endpoint. -/
theorem map_itemInterval (m lo hi : ℕ) :
    (itemInterval m lo hi).map Fin.valEmbedding = Finset.Ico lo (min hi m) := by
  ext g
  simp only [Finset.mem_map, Fin.valEmbedding_apply, itemInterval, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_Ico, lt_min_iff]
  constructor
  · rintro ⟨item, ⟨low, high⟩, rfl⟩
    exact ⟨low, high, item.isLt⟩
  · rintro ⟨low, high, bounded⟩
    exact ⟨⟨g, bounded⟩, ⟨low, high⟩, rfl⟩

theorem twoIntervals_map_val_iff {m : ℕ} (B : Finset (Fin m)) :
    TwoIntervals (B.map Fin.valEmbedding) ↔ HasAtMostIntervals 2 B := by
  constructor
  · rintro ⟨lo, hi, start, finish, shape⟩
    refine ⟨{(lo, hi), (start, finish)}, Finset.card_le_two, ?_⟩
    ext item
    calc
      item ∈ B ↔ Fin.valEmbedding item ∈ B.map Fin.valEmbedding :=
        (Finset.mem_map' Fin.valEmbedding).symm
      _ ↔ _ := by rw [shape]; simp [itemInterval, Finset.mem_Ico]
  · rintro ⟨intervals, count, rfl⟩
    have casesCount : intervals.card = 0 ∨ intervals.card = 1 ∨ intervals.card = 2 := by omega
    rcases casesCount with empty | one | two
    · obtain rfl := Finset.card_eq_zero.mp empty
      exact ⟨0, 0, 0, 0, by simp⟩
    · obtain ⟨⟨lo, hi⟩, rfl⟩ := Finset.card_eq_one.mp one
      exact ⟨lo, min hi m, 0, 0, by simp [map_itemInterval]⟩
    · obtain ⟨⟨lo, hi⟩, ⟨start, finish⟩, _, rfl⟩ := Finset.card_eq_two.mp two
      refine ⟨lo, min hi m, start, min finish m, ?_⟩
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.map_union, map_itemInterval]

/-- Recover the real items whose natural labels belong to a finite set. -/
noncomputable def realItems (m : ℕ) (B : Finset ℕ) : Finset (Fin m) :=
  B.preimage Fin.valEmbedding Fin.valEmbedding.injective.injOn

@[simp] theorem mem_realItems {m : ℕ} {B : Finset ℕ} {g : Fin m} :
    g ∈ realItems m B ↔ g.val ∈ B :=
  Finset.mem_preimage

theorem map_realItems_of_subset {m : ℕ} {B : Finset ℕ} {stock : Finset (Fin m)}
    (bounded : B ⊆ stock.map Fin.valEmbedding) :
    (realItems m B).map Fin.valEmbedding = B := by
  obtain ⟨items, _, rfl⟩ := Finset.subset_map_iff.mp bounded
  rw [realItems, Finset.preimage_map]


end FairDivision.BF.Addendum.ItemsThreeBoundedIntervals
