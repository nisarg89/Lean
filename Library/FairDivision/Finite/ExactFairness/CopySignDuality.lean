import FairDivision.Finite.ExactFairness.CopySignSides

/-!
# Negative price copies as positive copies for negated prices
-/

set_option autoImplicit false

namespace FairDivision

theorem negativeItemCopies_eq_positive_neg {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    negativeItemCopies A B p i =
      positiveItemCopies A B (fun g => -p g) i := by
  classical
  ext x
  rw [mem_negativeItemCopies, mem_positiveItemCopies]
  constructor
  · rintro ⟨howner,hp⟩
    exact ⟨howner, by simpa [itemCopyPrice] using (neg_pos.mpr hp)⟩
  · rintro ⟨howner,hp⟩
    exact ⟨howner, by simpa [itemCopyPrice] using (neg_pos.mp hp)⟩

theorem negativeCopyList_eq_positive_neg {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    negativeCopyList A B p i =
      positiveCopyList A B (fun g => -p g) i := by
  unfold negativeCopyList positiveCopyList
  rw [← negativeItemCopies_eq_positive_neg]
  rfl

theorem negativeSideCopies_eq_positive_neg {n m : ℕ}
    (A : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) (b : Bool) :
    negativeSideCopies A p i b =
      positiveSideCopies A (fun g => -p g) i b := by
  classical
  unfold negativeSideCopies positiveSideCopies
  congr 1
  ext g
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨h, by simpa using (neg_pos.mpr hp)⟩
  · rintro ⟨h, hp⟩
    exact ⟨h, by simpa using (neg_pos.mp hp)⟩

end FairDivision
