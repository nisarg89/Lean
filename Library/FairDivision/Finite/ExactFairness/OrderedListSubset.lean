import FairDivision.Finite.ExactFairness.OrderedListScores
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Pulling a finite set of listed entries back to list indices

Every distinct listed vertex has a first position. This lets the
ordered-index majorization bound apply to finite sets of vertices.
-/

set_option autoImplicit false

namespace FairDivision

/-- First index of an entry known to occur in a list. -/
noncomputable def listFirstIndex {α : Type*} [DecidableEq α]
    (l : List α) (x : α) (hx : x ∈ l) : Fin l.length :=
  ⟨l.idxOf x, List.idxOf_lt_length_iff.mpr hx⟩

/-- Fetching a vertex at its first index recovers the vertex. -/
theorem get_listFirstIndex {α : Type*} [DecidableEq α]
    (l : List α) (x : α) (hx : x ∈ l) :
    l.get (listFirstIndex l x hx) = x := by
  simpa [listFirstIndex, List.get_eq_getElem] using
    (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx))

/-- The first-index map is injective on distinct vertices. -/
theorem listFirstIndex_injective {α : Type*} [DecidableEq α]
    (l : List α) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (h : listFirstIndex l x hx = listFirstIndex l y hy) : x = y := by
  calc
    x = l.get (listFirstIndex l x hx) := (get_listFirstIndex l x hx).symm
    _ = l.get (listFirstIndex l y hy) := congrArg l.get h
    _ = y := get_listFirstIndex l y hy

/-- Sum over a finite set of listed vertices equals the sum over its
corresponding distinct list indices. -/
theorem exists_indexSet_sum {α : Type*} [DecidableEq α]
    (l : List α) (u : α → ℝ) (S : Finset α)
    (hS : ∀ x ∈ S, x ∈ l) :
    ∃ T : Finset (Fin l.length),
      T.card = S.card ∧
      (∑ x ∈ S, u x) = ∑ j ∈ T, u (l.get j) := by
  classical
  let f : S → Fin l.length :=
    fun x => listFirstIndex l x.1 (hS x.1 x.2)
  let T : Finset (Fin l.length) := S.attach.image f
  have hfinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact listFirstIndex_injective l
      (hS x.1 x.2) (hS y.1 y.2) h
  have hcard : T.card = S.card := by
    change (S.attach.image f).card = S.card
    rw [Finset.card_image_of_injective _ hfinj]
    simp
  have hsum : (∑ j ∈ T, u (l.get j)) = ∑ x ∈ S, u x := by
    change (∑ j ∈ S.attach.image f, u (l.get j)) =
      ∑ x ∈ S, u x
    rw [Finset.sum_image (fun x hx y hy h => hfinj h)]
    calc
      (∑ x ∈ S.attach, u (l.get (f x))) =
          ∑ x ∈ S.attach, u x.1 := by
            apply Finset.sum_congr rfl
            intro x _
            exact congrArg u (get_listFirstIndex l x.1 (hS x.1 x.2))
      _ = ∑ x ∈ S, u x := Finset.sum_attach S u
  exact ⟨T, hcard, hsum.symm⟩

/-- A set of at most `k` listed vertices has no greater score than
the first `k` vertices in descending list order. -/
theorem ordered_list_subset_sum_le_prefix {α : Type*} [DecidableEq α]
    (l : List α) (u : α → ℝ)
    (horder : l.Pairwise (fun x y => u x ≥ u y))
    (hnonneg : ∀ x ∈ l, 0 ≤ u x)
    (S : Finset α) (hS : ∀ x ∈ S, x ∈ l)
    {k : ℕ} (hk : k ≤ l.length) (hcard : S.card ≤ k) :
    (∑ x ∈ S, u x) ≤
      ∑ j : Fin k, u (l.get (Fin.castLE hk j)) := by
  obtain ⟨T, hTcard, hTsum⟩ := exists_indexSet_sum l u S hS
  rw [hTsum]
  exact ordered_list_index_sum_le_prefix l u horder hnonneg T hk
    (by simpa only [hTcard] using hcard)

/-- The sum of the first `k` entries of a nodup list equals the
finset sum over its `k`-entry prefix. -/
theorem sum_take_toFinset_eq_first {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (u : α → ℝ)
    {k : ℕ} (hk : k ≤ l.length) :
    (∑ x ∈ (l.take k).toFinset, u x) =
      ∑ j : Fin k, u (l.get (Fin.castLE hk j)) := by
  calc
    (∑ x ∈ (l.take k).toFinset, u x) =
        ((l.take k).map u).sum := List.sum_toFinset u hl.take
    _ = ∑ j : Fin (l.take k).length, u ((l.take k).get j) := by
          simpa only [List.get_eq_getElem] using
            (Fin.sum_univ_fun_getElem (l.take k) u).symm
    _ = ∑ j : Fin k, u (l.get (Fin.castLE hk j)) := by
          let e : Fin (l.take k).length ≃ Fin k :=
            finCongr (List.length_take_of_le hk)
          have hsum : (∑ j : Fin (l.take k).length,
              u ((l.take k).get j)) =
              ∑ j : Fin k, u ((l.take k).get (e.symm j)) := by
            apply Fintype.sum_equiv e
            intro j
            simp [e]
          rw [hsum]
          apply Finset.sum_congr rfl
          intro j _
          simp [e, List.get_eq_getElem]


/-- For a descending nodup list, every set of at most `k` entries
has no greater score than the actual first `k` entries. -/
theorem ordered_list_subset_sum_le_take {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (u : α → ℝ)
    (horder : l.Pairwise (fun x y => u x ≥ u y))
    (hnonneg : ∀ x ∈ l, 0 ≤ u x)
    (S : Finset α) (hS : ∀ x ∈ S, x ∈ l)
    {k : ℕ} (hk : k ≤ l.length) (hcard : S.card ≤ k) :
    (∑ x ∈ S, u x) ≤
      ∑ x ∈ (l.take k).toFinset, u x := by
  rw [sum_take_toFinset_eq_first l hl u hk]
  exact ordered_list_subset_sum_le_prefix l u horder hnonneg
    S hS hk hcard

/-- The same bound holds for every prefix length, including lengths
longer than the list. -/
theorem ordered_list_subset_sum_le_take_any {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (u : α → ℝ)
    (horder : l.Pairwise (fun x y => u x ≥ u y))
    (hnonneg : ∀ x ∈ l, 0 ≤ u x)
    (S : Finset α) (hS : ∀ x ∈ S, x ∈ l)
    (k : ℕ) (hcard : S.card ≤ k) :
    (∑ x ∈ S, u x) ≤
      ∑ x ∈ (l.take k).toFinset, u x := by
  by_cases hk : k ≤ l.length
  · exact ordered_list_subset_sum_le_take l hl u horder hnonneg
      S hS hk hcard
  · have hsubset : S ⊆ l.toFinset := by
      intro x hx
      simpa using hS x hx
    have hcardlen : S.card ≤ l.length := by
      calc
        S.card ≤ l.toFinset.card := Finset.card_le_card hsubset
        _ = l.length := List.toFinset_card_of_nodup hl
    have hbound := ordered_list_subset_sum_le_take l hl u horder
      hnonneg S hS (le_refl l.length) hcardlen
    simpa [List.take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_ge hk))]
      using hbound

end FairDivision
