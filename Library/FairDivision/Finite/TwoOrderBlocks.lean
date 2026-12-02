import FairDivision.Finite.OrderedBundles
import Mathlib.Data.Set.Finite.Lemmas

/-! Order-convex blocks and their realization as finite intervals. -/

set_option autoImplicit false

namespace FairDivision.Finite.TwoOrderBlocks

variable {Item : Type*} [LinearOrder Item]

/-- A set is a union of at most two order-convex blocks. -/
def TwoBlocks (C : Set Item) : Prop :=
  ∃ A B : Set Item, C = A ∪ B ∧ A.OrdConnected ∧ B.OrdConnected

/-- The two-interval property of an augmented set, ignoring the dummy coordinate. -/
def realTwoBlocks (dummy : Item) (C : Set Item) : Prop :=
  TwoBlocks (C \ {dummy})

/-- Deleting a lower bound of an order-convex set keeps it order-convex. -/
theorem ordConnected_diff_of_lowerBound (A : Set Item) (hA : A.OrdConnected) (e : Item)
    (hlow : ∀ x ∈ A, e ≤ x) : (A \ {e}).OrdConnected := by
  constructor
  intro x hx y hy z hz
  refine ⟨hA.out hx.1 hy.1 hz, fun hze => ?_⟩
  rw [Set.mem_singleton_iff] at hze
  apply hx.2
  rw [Set.mem_singleton_iff]
  exact le_antisymm (hz.1.trans hze.le) (hlow x hx.1)

/-- Deleting a lower bound of a union of two order-convex blocks keeps two blocks. -/
theorem twoBlocks_diff_of_lowerBound (C : Set Item) (hC : TwoBlocks C) (e : Item)
    (hlow : ∀ x ∈ C, e ≤ x) : TwoBlocks (C \ {e}) := by
  obtain ⟨A, B, rfl, hA, hB⟩ := hC
  refine ⟨A \ {e}, B \ {e}, ?_,
    ordConnected_diff_of_lowerBound A hA e (fun x hx => hlow x (Or.inl hx)),
    ordConnected_diff_of_lowerBound B hB e (fun x hx => hlow x (Or.inr hx))⟩
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  tauto

/-- Deleting a real endpoint (the least element) from a two-interval real part gives a
two-interval candidate. The endpoint can be chosen as the least element. -/
theorem endpoint_realTwoBlocks [Fintype Item] (dummy : Item) :
    ∀ B : Set Item, dummy ∉ B → B.Nonempty → realTwoBlocks dummy B →
      ∃ e ∈ B, realTwoBlocks dummy (B \ {e}) := by
  intro B hd hne hB
  have hBdiff : B \ {dummy} = B := Set.sdiff_singleton_eq_self hd
  have hB' : TwoBlocks B := by
    unfold realTwoBlocks at hB
    rwa [hBdiff] at hB
  obtain ⟨e, he, hmin⟩ := Set.exists_min_image B id (Set.toFinite B) hne
  refine ⟨e, he, ?_⟩
  have hdel : dummy ∉ B \ {e} := fun h => hd h.1
  unfold realTwoBlocks
  rw [Set.sdiff_singleton_eq_self hdel]
  exact twoBlocks_diff_of_lowerBound B hB' e (fun x hx => hmin x hx)

/-- Adding or removing the dummy does not change the two-interval property. -/
theorem ignoreDummy_realTwoBlocks (dummy : Item) (C : Set Item) (hC : dummy ∉ C) :
    realTwoBlocks dummy (insert dummy C) ↔ realTwoBlocks dummy C := by
  have h1 : insert dummy C \ {dummy} = C := by
    ext x
    by_cases hx : x = dummy
    · rw [hx]; simp [hC]
    · simp [hx]
  have h2 : C \ {dummy} = C := Set.sdiff_singleton_eq_self hC
  unfold realTwoBlocks
  rw [h1, h2]

private theorem itemInterval_ordConnected (m a b : ℕ) :
    (itemInterval m a b : Set (Fin m)).OrdConnected := by
  constructor
  intro x hx y hy z hz
  simp only [Finset.mem_coe, itemInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  exact ⟨Nat.le_trans hx.1 hz.1, Nat.lt_of_le_of_lt hz.2 hy.2⟩

private theorem ordConnected_eq_itemInterval {m : ℕ} {S : Set (Fin m)}
    (hS : S.OrdConnected) : ∃ ab : ℕ × ℕ, S = itemInterval m ab.1 ab.2 := by
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S id (Set.toFinite S) hne
    obtain ⟨b, hb, hmax⟩ := Set.exists_max_image S id (Set.toFinite S) hne
    refine ⟨(a.val, b.val + 1), ?_⟩
    ext z
    simp only [Finset.mem_coe, itemInterval, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hz => ⟨hmin z hz, Nat.lt_succ_of_le (hmax z hz)⟩,
      fun hz => hS.out ha hb ⟨hz.1, Nat.le_of_lt_succ hz.2⟩⟩
  · refine ⟨(0, 0), ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    ext z
    simp [itemInterval]

/-- The geometric and query formulations describe exactly the same real bundles. -/
theorem twoBlocks_iff_hasAtMostIntervals {m : ℕ} (B : Finset (Fin m)) :
    TwoBlocks (B : Set (Fin m)) ↔ HasAtMostIntervals 2 B := by
  classical
  constructor
  · rintro ⟨S, T, h, hS, hT⟩
    obtain ⟨a, rfl⟩ := ordConnected_eq_itemInterval hS
    obtain ⟨b, rfl⟩ := ordConnected_eq_itemInterval hT
    refine ⟨{a, b}, Finset.card_le_two, Finset.coe_injective ?_⟩
    simpa only [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.coe_union] using h
  · rintro ⟨I, hI, rfl⟩
    have hc : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by omega
    rcases hc with hc | hc | hc
    · obtain rfl := Finset.card_eq_zero.mp hc
      exact ⟨∅, ∅, by simp, inferInstance, inferInstance⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨_, ∅, by simp, itemInterval_ordConnected m a.1 a.2, inferInstance⟩
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
      exact ⟨_, _, by simp, itemInterval_ordConnected m a.1 a.2,
        itemInterval_ordConnected m b.1 b.2⟩

end FairDivision.Finite.TwoOrderBlocks
