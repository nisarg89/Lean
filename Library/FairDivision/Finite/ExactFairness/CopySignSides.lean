import FairDivision.Finite.ExactFairness.CopyPriceLists
import FairDivision.Finite.ExactFairness.OwnedCopyCard
import FairDivision.Finite.ExactFairness.AgentCopyPairing

/-!
# Positive and negative item-copy sets by original allocation side

Each sign-specific owner set is the disjoint union of the false-tagged
copies from `A` and true-tagged copies from `B`.
-/

set_option autoImplicit false

namespace FairDivision

noncomputable def positiveSideCopies {n m : ℕ}
    (A : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) (b : Bool) : Finset (CopyVertex m) := by
  classical
  exact ((assignmentFiber A i).filter (fun g => 0 < p g)).image
    (fun g => (g,b))

noncomputable def negativeSideCopies {n m : ℕ}
    (A : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) (b : Bool) : Finset (CopyVertex m) := by
  classical
  exact ((assignmentFiber A i).filter (fun g => p g < 0)).image
    (fun g => (g,b))

theorem mem_positiveItemCopies {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) (x : CopyVertex m) :
    x ∈ positiveItemCopies A B p i ↔
      itemCopyOwner A B x = i ∧ 0 < itemCopyPrice p x := by
  classical
  simp only [positiveItemCopies, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_negativeItemCopies {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) (x : CopyVertex m) :
    x ∈ negativeItemCopies A B p i ↔
      itemCopyOwner A B x = i ∧ itemCopyPrice p x < 0 := by
  classical
  simp only [negativeItemCopies, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Positive owner copies split by original allocation. -/
theorem positiveItemCopies_eq_sides {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    positiveItemCopies A B p i =
      positiveSideCopies A p i false ∪
        positiveSideCopies B p i true := by
  classical
  ext ⟨g, b⟩
  simp only [positiveItemCopies, positiveSideCopies,
    Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  cases b <;> simp [assignmentFiber, itemCopyOwner, itemCopyPrice]

/-- Negative owner copies split by original allocation. -/
theorem negativeItemCopies_eq_sides {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    negativeItemCopies A B p i =
      negativeSideCopies A p i false ∪
        negativeSideCopies B p i true := by
  classical
  ext ⟨g, b⟩
  simp only [negativeItemCopies, negativeSideCopies,
    Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  cases b <;> simp [assignmentFiber, itemCopyOwner, itemCopyPrice]

/-- The two original allocation sides have disjoint copy tags. -/
theorem positiveSideCopies_disjoint {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    Disjoint (positiveSideCopies A p i false)
      (positiveSideCopies B p i true) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hy
  cases congrArg Prod.snd hh

theorem negativeSideCopies_disjoint {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    Disjoint (negativeSideCopies A p i false)
      (negativeSideCopies B p i true) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hy
  cases congrArg Prod.snd hh

end FairDivision
