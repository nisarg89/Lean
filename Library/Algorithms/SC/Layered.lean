import Mathlib

/-! Pruning and counting in directed graphs with an increasing level function. -/
noncomputable section
namespace SantaClaus
open Relation

/-- Choose one incoming arc per reachable nonroot vertex. The branching
preserves every reachable vertex, including any designated terminals. -/
theorem pruneReachable {V : Type} (root : V) (level : V → ℕ) (edge : V → V → Prop)
    (hs : ∀ x y, edge x y → level x < level y) :
    ∃ sub : V → V → Prop,
      (∀ x y, sub x y → edge x y) ∧
      (∀ x y z, sub x z → sub y z → x = y) ∧
      (∀ x, ReflTransGen sub root x ↔ ReflTransGen edge root x) ∧
      (∀ x y, sub x y → ReflTransGen sub root x ∧ y ≠ root) := by
  classical
  let active (y : V) := ReflTransGen edge root y ∧ y ≠ root
  have prev (y : V) (h : active y) : ∃ x, ReflTransGen edge root x ∧ edge x y :=
    h.1.cases_tail.resolve_left h.2
  let parent (y : V) := if h : active y then (prev y h).choose else root
  have spec (y : V) (h : active y) :
      ReflTransGen edge root (parent y) ∧ edge (parent y) y := by
    dsimp [parent]
    rw [dite_eq_left h]
    exact (prev y h).choose_spec
  let sub (x y : V) := active y ∧ x = parent y
  have inc (x y : V) (h : sub x y) : edge x y := h.2.symm ▸ (spec y h.1).2
  have preserve (x : V) (h : ReflTransGen edge root x) : ReflTransGen sub root x := by
    induction x using WellFounded.induction (measure level).wf with
    | h x ih =>
      by_cases hx : x = root
      · subst x
        exact .refl
      have ha : active x := ⟨h, hx⟩
      have hp := spec x ha
      exact (ih (parent x) (hs _ _ hp.2) hp.1).tail ⟨ha, rfl⟩
  refine ⟨sub, inc, fun _ _ _ h₁ h₂ => h₁.2.trans h₂.2.symm, ?_, ?_⟩
  · intro x
    refine ⟨?_, preserve x⟩
    intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (inc _ _ e)
  · intro x y h
    rw [h.2]
    exact ⟨preserve _ (spec y h.1).1, h.1.2⟩

/-- Disjoint child sets make the next layer's cardinality an exact product. -/
theorem layerCard {V : Type} [Finite V] (root : V) (level : V → ℕ)
    (edge : V → V → Prop) (k B : ℕ) (h₀ : level root = 0)
    (hs : ∀ x y, edge x y → level y = level x + 1)
    (hu : ∀ x y z, edge x z → edge y z → x = y)
    (hb : ∀ x, ReflTransGen edge root x → level x = k → {y | edge x y}.ncard = B) :
    {x | ReflTransGen edge root x ∧ level x = k+1}.ncard =
      {x | ReflTransGen edge root x ∧ level x = k}.ncard * B := by
  classical
  let _ := Fintype.ofFinite V
  let nodes (n : ℕ) := {x | ReflTransGen edge root x ∧ level x = n}.toFinset
  let nexts (x : V) := {y | edge x y}.toFinset
  have decomp : nodes (k+1) = (nodes k).biUnion nexts := by
    ext y
    simp only [nodes, nexts, Finset.mem_biUnion, Set.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy, hlevel⟩
      rcases hy.cases_tail with rfl | ⟨x, hx, hxy⟩
      · omega
      · exact ⟨x, ⟨hx, Nat.add_right_cancel ((hs x y hxy).symm.trans hlevel)⟩, hxy⟩
    · rintro ⟨x, ⟨hx, hlevel⟩, hxy⟩
      exact ⟨hx.tail hxy, by rw [hs _ _ hxy, hlevel]⟩
  have hd : (nodes k : Set V).PairwiseDisjoint nexts := by
    intro x _ y _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hx hy
    exact hne (hu x y z (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy))
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  change (nodes (k+1)).card = (nodes k).card * B
  rw [decomp, Finset.card_biUnion hd]
  calc
    _ = ∑ _x ∈ nodes k, B := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hm := Set.mem_toFinset.mp hx
      exact (Set.ncard_eq_toFinset_card' _).symm.trans (hb x hm.1 hm.2)
    _ = _ := by simp

end SantaClaus
