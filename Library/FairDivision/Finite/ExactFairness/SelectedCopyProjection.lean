import FairDivision.Finite.ExactFairness.CopySignSides
import FairDivision.Finite.ExactFairness.RecoloredAllocations
import Mathlib.Data.Finset.Card

/-!
# Projecting selected item copies to recolored bundles

One copy per item is selected in each color. Projection from selected
copies to items is injective, and every selected owner copy belongs to
the corresponding recolored bundle.
-/

set_option autoImplicit false

namespace FairDivision

/-- Selecting exactly one of each item's two copies makes item
projection injective on the selected color. -/
theorem copyProjection_injOn_selected {m : ℕ}
    (C : Finset (CopyVertex m))
    (hItem : ∀ g : Fin m, ((g, false) ∈ C) ↔ ((g, true) ∉ C)) :
    Set.InjOn Prod.fst {x | x ∈ C} := by
  intro x hx y hy hxy
  rcases x with ⟨g, b⟩
  rcases y with ⟨h, c⟩
  simp only at hxy
  subst h
  cases b <;> cases c
  · rfl
  · exact False.elim ((hItem g).mp hx hy)
  · exact False.elim ((hItem g).mp hy hx)
  · rfl

/-- Item projection is also injective on the complementary color. -/
theorem copyProjection_injOn_unselected {m : ℕ}
    (C : Finset (CopyVertex m))
    (hItem : ∀ g : Fin m, ((g, false) ∈ C) ↔ ((g, true) ∉ C)) :
    Set.InjOn Prod.fst {x | x ∉ C} := by
  intro x hx y hy hxy
  rcases x with ⟨g, b⟩
  rcases y with ⟨h, c⟩
  simp only at hxy
  subst h
  have hxn : (g,b) ∉ C := hx
  have hyn : (g,c) ∉ C := hy
  cases b <;> cases c
  · rfl
  · exact False.elim (hxn ((hItem g).mpr hyn))
  · exact False.elim (hyn ((hItem g).mpr hxn))
  · rfl

/-- A selected positive owner copy projects into the first recolored
bundle's positive-price items. -/
theorem selectedPositiveCopies_image_subset_first {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (i : Fin n) :
    ((positiveItemCopies A B p i).filter (· ∈ C)).image Prod.fst ⊆
      (assignmentFiber (firstRecoloring A B C) i).filter (fun g => 0 < p g) := by
  classical
  intro g hg
  obtain ⟨⟨h,b⟩, hx, heq⟩ := Finset.mem_image.mp hg
  change h = g at heq
  subst h
  obtain ⟨hpos,hsel⟩ := Finset.mem_filter.mp hx
  obtain ⟨howner,hprice⟩ :=
    (mem_positiveItemCopies A B p i (g,b)).mp hpos
  have hfirst := firstRecoloring_of_mem A B C hC g b hsel
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hfirst.trans howner⟩
  · simpa [itemCopyPrice] using hprice

/-- An unselected positive owner copy projects into the second
recolored bundle's positive-price items. -/
theorem unselectedPositiveCopies_image_subset_second {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (i : Fin n) :
    ((positiveItemCopies A B p i).filter (· ∉ C)).image Prod.fst ⊆
      (assignmentFiber (secondRecoloring A B C) i).filter (fun g => 0 < p g) := by
  classical
  intro g hg
  obtain ⟨⟨h,b⟩, hx, heq⟩ := Finset.mem_image.mp hg
  change h = g at heq
  subst h
  obtain ⟨hpos,hsel⟩ := Finset.mem_filter.mp hx
  obtain ⟨howner,hprice⟩ :=
    (mem_positiveItemCopies A B p i (g,b)).mp hpos
  have hsecond := secondRecoloring_of_not_mem A B C hC g b hsel
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hsecond.trans howner⟩
  · simpa [itemCopyPrice] using hprice

end FairDivision
