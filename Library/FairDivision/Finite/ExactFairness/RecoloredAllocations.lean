import FairDivision.Finite.ExactFairness.PricePairOpposite

/-!
# Allocations reconstructed from a two-coloring of item copies

The first color selects one of each item's two copies; the second
selects the other. The owner of each selected copy becomes the new
owner of its item.
-/

set_option autoImplicit false

namespace FairDivision

/-- Allocation obtained by selecting the copies in `C`. -/
noncomputable def firstRecoloring {n m : ℕ}
    (A B : Fin m → Fin n) (C : Finset (CopyVertex m)) :
    Fin m → Fin n :=
  fun g => if (g, false) ∈ C then A g else B g

/-- Allocation obtained by selecting the copies outside `C`. -/
noncomputable def secondRecoloring {n m : ℕ}
    (A B : Fin m → Fin n) (C : Finset (CopyVertex m)) :
    Fin m → Fin n :=
  fun g => if (g, false) ∈ C then B g else A g

/-- A selected copy has the owner given by the first recoloring. -/
theorem firstRecoloring_of_mem {n m : ℕ}
    (A B : Fin m → Fin n) (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (g : Fin m) (b : Bool) (hmem : (g,b) ∈ C) :
    firstRecoloring A B C g = itemCopyOwner A B (g,b) := by
  have hopp := itemCopy_colors_opposite C hC g
  cases b with
  | false => simp [firstRecoloring, itemCopyOwner, hmem]
  | true =>
      have hno : (g,false) ∉ C := by
        intro hyes
        exact (hopp.mp hyes) hmem
      simp [firstRecoloring, itemCopyOwner, hno]

/-- An unselected copy has the owner given by the second recoloring. -/
theorem secondRecoloring_of_not_mem {n m : ℕ}
    (A B : Fin m → Fin n) (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (g : Fin m) (b : Bool) (hnot : (g,b) ∉ C) :
    secondRecoloring A B C g = itemCopyOwner A B (g,b) := by
  have hopp := itemCopy_colors_opposite C hC g
  cases b with
  | false => simp [secondRecoloring, itemCopyOwner, hnot]
  | true =>
      have hyes : (g,false) ∈ C := hopp.mpr hnot
      simp [secondRecoloring, itemCopyOwner, hyes]

end FairDivision
