import FairDivision.Finite.ExactFairness.RecoloredAllocations
import FairDivision.Finite.ExactFairness.OwnedCopyCard

/-!
# Selecting the unique colored copy of each item
-/

set_option autoImplicit false

namespace FairDivision

/-- The item copy chosen by the first color. -/
noncomputable def selectedCopy {m : ℕ}
    (C : Finset (CopyVertex m)) (g : Fin m) : CopyVertex m :=
  (g, if (g, false) ∈ C then false else true)

/-- The unique chosen copy belongs to the selected color. -/
theorem selectedCopy_mem {m : ℕ}
    (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (g : Fin m) : selectedCopy C g ∈ C := by
  have hopp := itemCopy_colors_opposite C hC g
  by_cases h : (g, false) ∈ C
  · simpa [selectedCopy, h] using h
  · have ht : (g, true) ∈ C := by
      by_contra hnot
      exact h (hopp.mpr hnot)
    simpa [selectedCopy, h] using ht

/-- Any colored copy of an item is the chosen one. -/
theorem selectedCopy_eq_of_mem {m : ℕ}
    (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (g : Fin m) (b : Bool) (hb : (g,b) ∈ C) :
    selectedCopy C g = (g,b) := by
  have hopp := itemCopy_colors_opposite C hC g
  cases b with
  | false => simp [selectedCopy, hb]
  | true =>
      have hno : (g, false) ∉ C := by
        intro hf
        exact (hopp.mp hf) hb
      simp [selectedCopy, hno]

/-- Selecting a copy never changes its item. -/
theorem selectedCopy_injective {m : ℕ}
    (C : Finset (CopyVertex m)) : Function.Injective (selectedCopy C) := by
  intro g h heq
  exact congrArg Prod.fst heq

/-- Selected copies owned by one agent are exactly the chosen copies
of the first recoloring's bundle. -/
theorem selected_owned_eq_image {n m : ℕ}
    (A B : Fin m → Fin n) (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (i : Fin n) :
    (ownedItemCopies A B i).filter (· ∈ C) =
      (assignmentFiber (firstRecoloring A B C) i).image
        (selectedCopy C) := by
  classical
  ext x
  constructor
  · intro hx
    have howned : itemCopyOwner A B x = i :=
      (mem_ownedItemCopies A B i x).mp (Finset.mem_filter.mp hx).1
    have hxC : x ∈ C := (Finset.mem_filter.mp hx).2
    let g := x.1
    have hsel : selectedCopy C g = x := by
      cases x with
      | mk g b => exact selectedCopy_eq_of_mem C hC g b hxC
    have hg : firstRecoloring A B C g = i := by
      rw [firstRecoloring_of_mem A B C hC g x.2 (by
        simpa [g] using hxC)]
      exact howned
    exact Finset.mem_image.mpr
      ⟨g, by simpa [assignmentFiber] using hg, hsel⟩
  · intro hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    have hsel := selectedCopy_mem C hC g
    have howner : itemCopyOwner A B (selectedCopy C g) = i := by
      have hg' : firstRecoloring A B C g = i := by
        simpa [assignmentFiber] using hg
      have hcopy := firstRecoloring_of_mem A B C hC g
        (selectedCopy C g).2 hsel
      simpa [selectedCopy] using hcopy.symm.trans hg'
    exact Finset.mem_filter.mpr
      ⟨(mem_ownedItemCopies A B i _).mpr howner, hsel⟩

end FairDivision
