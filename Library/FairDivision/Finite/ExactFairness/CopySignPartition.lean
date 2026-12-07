import FairDivision.Finite.ExactFairness.CopyPriceLists
import Mathlib.Tactic.Linarith

/-!
# The three price-sign classes partition each agent's item copies

Positive, negative, and zero-price lists are disjoint and together
contain exactly the two-allocation copies owned by the agent.
-/

set_option autoImplicit false

namespace FairDivision

noncomputable def ownedItemCopies {n m : ℕ}
    (A B : Fin m → Fin n) (i : Fin n) :
    Finset (Fin m × Bool) := by
  classical
  exact Finset.univ.filter (fun x => itemCopyOwner A B x = i)

theorem sign_copies_partition {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    positiveItemCopies A B p i ∪
      (negativeItemCopies A B p i ∪ zeroItemCopies A B p i) =
        ownedItemCopies A B i := by
  classical
  ext x
  simp only [Finset.mem_union, positiveItemCopies, negativeItemCopies,
    zeroItemCopies, ownedItemCopies, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (h | h | h) <;> exact h.1
  · intro hown
    rcases lt_trichotomy (itemCopyPrice p x) 0 with hneg | hzero | hpos
    · exact Or.inr (Or.inl ⟨hown, hneg⟩)
    · exact Or.inr (Or.inr ⟨hown, hzero⟩)
    · exact Or.inl ⟨hown, hpos⟩

theorem positive_negative_disjoint {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    Disjoint (positiveItemCopies A B p i)
      (negativeItemCopies A B p i) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hxpos hxneg
  simp only [positiveItemCopies, negativeItemCopies, Finset.mem_filter,
    Finset.mem_univ, true_and] at hxpos hxneg
  linarith [hxpos.2, hxneg.2]

theorem positive_zero_disjoint {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    Disjoint (positiveItemCopies A B p i)
      (zeroItemCopies A B p i) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hxpos hxzero
  simp only [positiveItemCopies, zeroItemCopies, Finset.mem_filter,
    Finset.mem_univ, true_and] at hxpos hxzero
  linarith [hxpos.2, hxzero.2]

theorem negative_zero_disjoint {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    Disjoint (negativeItemCopies A B p i)
      (zeroItemCopies A B p i) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hxneg hxzero
  simp only [negativeItemCopies, zeroItemCopies, Finset.mem_filter,
    Finset.mem_univ, true_and] at hxneg hxzero
  linarith [hxneg.2, hxzero.2]

end FairDivision
