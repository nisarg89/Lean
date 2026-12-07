import FairDivision.Computation.Optimization.Prefixes.PrefixPositive
import FairDivision.Finite.ExactFairness.SelectedCopyProjection

/-!
# Prefix values of colored copies and recolored bundles

Projection preserves the prefix maximum on each color because each
item contributes at most one selected copy. The corresponding items
belong to the recolored agent bundle.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The first recolored bundle dominates every prefix selected from
its positive owner copies. -/
theorem selectedPositivePrefix_le_first {n m : ℕ}
    (A B : Allocation n m) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (i : Fin n) (k : ℕ) :
    finitePrefixBest (itemCopyPrice p)
      ((positiveItemCopies A B p i).filter (· ∈ C)) k ≤
      prefixBest p (bundle (firstRecoloring A B C) i) k := by
  classical
  let S := (positiveItemCopies A B p i).filter (· ∈ C)
  have hItem : ∀ g : Fin m, ((g,false) ∈ C) ↔ ((g,true) ∉ C) :=
    itemCopy_colors_opposite C hC
  have hsub : S ⊆ C := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hinj : Set.InjOn Prod.fst S :=
    (copyProjection_injOn_selected C hItem).mono (by
      intro x hx
      exact hsub hx)
  have hproj := finitePrefixBest_image_of_injOn
    Prod.fst p S hinj k
  have hcopy : finitePrefixBest (itemCopyPrice p) S k =
      finitePrefixBest p (S.image Prod.fst) k := by
    change finitePrefixBest (itemCopyPrice p) S k =
      finitePrefixBest p (S.image Prod.fst) k at hproj
    exact hproj
  calc
    finitePrefixBest (itemCopyPrice p) S k =
        finitePrefixBest p (S.image Prod.fst) k := hcopy
    _ ≤ finitePrefixBest p
        ((bundle (firstRecoloring A B C) i).filter (fun g => 0 < p g)) k :=
      finitePrefixBest_mono_ground p _ _
        (selectedPositiveCopies_image_subset_first A B p C hC i) k
    _ ≤ finitePrefixBest p (bundle (firstRecoloring A B C) i) k :=
      finitePrefixBest_mono_ground p _ _ (Finset.filter_subset _ _) k
    _ = prefixBest p (bundle (firstRecoloring A B C) i) k :=
      finitePrefixBest_fin p _ k

/-- The second recolored bundle dominates every prefix selected from
its positive owner copies. -/
theorem unselectedPositivePrefix_le_second {n m : ℕ}
    (A B : Allocation n m) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (i : Fin n) (k : ℕ) :
    finitePrefixBest (itemCopyPrice p)
      ((positiveItemCopies A B p i).filter (· ∉ C)) k ≤
      prefixBest p (bundle (secondRecoloring A B C) i) k := by
  classical
  let S := (positiveItemCopies A B p i).filter (· ∉ C)
  have hItem : ∀ g : Fin m, ((g,false) ∈ C) ↔ ((g,true) ∉ C) :=
    itemCopy_colors_opposite C hC
  have hsub : S ⊆ (Finset.univ : Finset (CopyVertex m)).filter (· ∉ C) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hinj : Set.InjOn Prod.fst S :=
    (copyProjection_injOn_unselected C hItem).mono (by
      intro x hx
      exact (Finset.mem_filter.mp hx).2)
  have hproj := finitePrefixBest_image_of_injOn
    Prod.fst p S hinj k
  have hcopy : finitePrefixBest (itemCopyPrice p) S k =
      finitePrefixBest p (S.image Prod.fst) k := by
    change finitePrefixBest (itemCopyPrice p) S k =
      finitePrefixBest p (S.image Prod.fst) k at hproj
    exact hproj
  calc
    finitePrefixBest (itemCopyPrice p) S k =
        finitePrefixBest p (S.image Prod.fst) k := hcopy
    _ ≤ finitePrefixBest p
        ((bundle (secondRecoloring A B C) i).filter (fun g => 0 < p g)) k :=
      finitePrefixBest_mono_ground p _ _
        (unselectedPositiveCopies_image_subset_second A B p C hC i) k
    _ ≤ finitePrefixBest p (bundle (secondRecoloring A B C) i) k :=
      finitePrefixBest_mono_ground p _ _ (Finset.filter_subset _ _) k
    _ = prefixBest p (bundle (secondRecoloring A B C) i) k :=
      finitePrefixBest_fin p _ k

end FairDivision.Optimization
