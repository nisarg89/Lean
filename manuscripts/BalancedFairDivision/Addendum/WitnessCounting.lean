import BalancedFairDivision.Addendum.Definitions

/-! Counting the residual bundles queried by the nonadaptive upper bound. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum

private theorem union_two_intervals {m : ℕ} {B : Finset (Fin m)}
    (h : HasAtMostIntervals 2 B) :
    ∃ a b c d : ℕ, B = itemInterval m a b ∪ itemInterval m c d := by
  obtain ⟨I, hcard, rfl⟩ := h
  have emptyInterval : itemInterval m 0 0 = ∅ := by
    ext g
    simp [itemInterval]
  by_cases hI : I.Nonempty
  · obtain ⟨first, hfirst⟩ := hI
    have hrest : (I.erase first).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hfirst]
      omega
    by_cases hJ : (I.erase first).Nonempty
    · obtain ⟨second, hsecond⟩ := hJ
      have hlast : ((I.erase first).erase second).card = 0 := by
        rw [Finset.card_erase_of_mem hsecond]
        omega
      have hsingle : I.erase first = {second} := by
        rw [← Finset.insert_erase hsecond, Finset.card_eq_zero.mp hlast]
        simp
      have hpair : I = insert first {second} := by
        rw [← Finset.insert_erase hfirst, hsingle]
      refine ⟨first.1, first.2, second.1, second.2, ?_⟩
      simp [hpair, Finset.biUnion_insert]
    · have hsingle : I = {first} := by
        rw [← Finset.insert_erase hfirst, Finset.not_nonempty_iff_eq_empty.mp hJ,
          Finset.insert_empty]
      exact ⟨first.1, first.2, 0, 0, by simp [hsingle, emptyInterval]⟩
  · exact ⟨0, 0, 0, 0, by simp [Finset.not_nonempty_iff_eq_empty.mp hI, emptyInterval]⟩

private theorem interval_clamp (m a b : ℕ) :
    itemInterval m a b = itemInterval m (min a m) (max (min a m) (min b m)) := by
  ext g
  have hg := g.isLt
  simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem ordered_intervals {m : ℕ} {B : Finset (Fin m)}
    (h : HasAtMostIntervals 2 B) :
    ∃ a b c d : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ m ∧
      B = itemInterval m a b ∪ itemInterval m c d := by
  have order (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) (hbm : b ≤ m)
      (hdm : d ≤ m) (hac : a ≤ c) :
      ∃ start finish next stop : ℕ,
        start ≤ finish ∧ finish ≤ next ∧ next ≤ stop ∧ stop ≤ m ∧
        itemInterval m a b ∪ itemInterval m c d =
          itemInterval m start finish ∪ itemInterval m next stop := by
    by_cases hbc : b ≤ c
    · exact ⟨a, b, c, d, hab, hbc, hcd, hdm, rfl⟩
    · refine ⟨a, max b d, m, m, by omega, by omega, le_rfl, le_rfl, ?_⟩
      ext g
      simp only [Finset.mem_union, itemInterval, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
  obtain ⟨a, b, c, d, rfl⟩ := union_two_intervals h
  rw [interval_clamp m a b, interval_clamp m c d]
  by_cases hac : min a m ≤ min c m
  · exact order _ _ _ _ (by omega) (by omega) (by omega) (by omega) hac
  · rw [Finset.union_comm]
    exact order _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem card_itemInterval {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    (itemInterval m a b).card = b - a := by
  let embed : Fin (b - a) ↪ Fin m :=
    ⟨fun offset => ⟨a + offset.val, by have := offset.isLt; omega⟩,
      fun left right eq => Fin.ext (by
        have he := congrArg Fin.val eq
        change a + left.val = a + right.val at he
        omega)⟩
  have heq : itemInterval m a b = Finset.univ.map embed := by
    ext g
    simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hstart, hfinish⟩
      exact ⟨⟨g.val - a, by omega⟩, Fin.ext (by
        change a + (g.val - a) = g.val
        omega)⟩
    · rintro ⟨offset, rfl⟩
      have hoffset := offset.isLt
      change a ≤ a + offset.val ∧ a + offset.val < b
      omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private noncomputable def queriesOfCard (m size : ℕ) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter fun B => HasAtMostIntervals 2 B ∧ B.card = size

private theorem card_queriesOfCard (m size : ℕ) :
    (queriesOfCard m size).card ≤ (size + 1) * (m + 1)^2 := by
  classical
  let decode (code : Fin (size + 1) × Fin (m + 1) × Fin (m + 1)) : Finset (Fin m) :=
    itemInterval m code.2.1.val (code.2.1.val + code.1.val) ∪
      itemInterval m code.2.2.val (code.2.2.val + (size - code.1.val))
  have hcover : queriesOfCard m size ⊆ Finset.univ.image decode := by
    intro B hB
    have hmem : HasAtMostIntervals 2 B ∧ B.card = size := by
      simpa [queriesOfCard] using hB
    obtain ⟨a, b, c, d, hab, hbc, hcd, hdm, heq⟩ := ordered_intervals hmem.1
    have hdisjoint : Disjoint (itemInterval m a b) (itemInterval m c d) := by
      rw [Finset.disjoint_left]
      intro g hleft hright
      simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hleft hright
      omega
    have hsize := hmem.2
    rw [heq, Finset.card_union_of_disjoint hdisjoint,
      card_itemInterval hab (by omega), card_itemInterval hcd hdm] at hsize
    apply Finset.mem_image.mpr
    refine ⟨(⟨b - a, by omega⟩, ⟨a, by omega⟩, ⟨c, by omega⟩), Finset.mem_univ _, ?_⟩
    change itemInterval m a (a + (b - a)) ∪ itemInterval m c (c + (size - (b - a))) = B
    rw [show a + (b - a) = b by omega, show c + (size - (b - a)) = d by omega]
    exact heq.symm
  calc
    _ ≤ (Finset.univ.image decode).card := Finset.card_le_card hcover
    _ ≤ _ := Finset.card_image_le
    _ = _ := by simp [Fintype.card_prod, pow_two]

/-- The fixed query family, with natural subtraction on residual sizes. -/
noncomputable def nonadaptiveWitnessQueries (m q : ℕ) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter fun B =>
    HasAtMostIntervals 2 B ∧ (B.card = q - 1 ∨ B.card = q - 2 ∨ B.card = q - 3)

theorem mem_nonadaptiveWitnessQueries {m q : ℕ} {B : Finset (Fin m)} :
    B ∈ nonadaptiveWitnessQueries m q ↔
      HasAtMostIntervals 2 B ∧ (B.card = q - 1 ∨ B.card = q - 2 ∨ B.card = q - 3) := by
  classical
  simp [nonadaptiveWitnessQueries]

theorem card_nonadaptiveWitnessQueries (m q : ℕ) :
    (nonadaptiveWitnessQueries m q).card ≤ 3 * (q + 1) * (m + 1)^2 := by
  classical
  let first := queriesOfCard m (q - 1)
  let second := queriesOfCard m (q - 2)
  let third := queriesOfCard m (q - 3)
  have hcover : nonadaptiveWitnessQueries m q ⊆ first ∪ (second ∪ third) := by
    intro B hB
    rw [mem_nonadaptiveWitnessQueries] at hB
    simpa [first, second, third, queriesOfCard, and_or_left] using hB
  have hbound (size : ℕ) (hsize : size ≤ q) :
      (queriesOfCard m size).card ≤ (q + 1) * (m + 1)^2 :=
    (card_queriesOfCard m size).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hsize 1))
  calc
    _ ≤ (first ∪ (second ∪ third)).card := Finset.card_le_card hcover
    _ ≤ first.card + (second ∪ third).card := Finset.card_union_le _ _
    _ ≤ first.card + (second.card + third.card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (hbound _ (Nat.sub_le _ _))
      (Nat.add_le_add (hbound _ (Nat.sub_le _ _)) (hbound _ (Nat.sub_le _ _)))
    _ = _ := by ring


end FairDivision.BF.Addendum
