import BalancedFairDivision.Addendum.IdenticalHeadlineJNonempty
import Mathlib.Data.Set.Finite.Lemmas

/-! Discharge of the real-endpoint hypothesis of `J_nonempty_of_twoIntervals`
(`thm:items-identical`, TeX: "Deleting the dummy or a real endpoint shows that the interval is
nonempty"). Items are linearly ordered. A real part has two real intervals when it is a union
of at most two order-convex blocks (`TwoBlocks`). The dummy is ignored, so the two-interval
property of an augmented set `C` is `TwoBlocks (C \ {dummy})`. Deleting the least element of a
nonempty finite set keeps each block order-convex, which gives the endpoint case. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineEndpointDelete

open BalancedFairDivision.Addendum.IdenticalHeadlineJNonempty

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
two-interval candidate. This is the `endpoint` hypothesis of `J_nonempty_of_twoIntervals`. -/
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

/-- The interval `J(B)` of a two-interval augmented set is nonempty, with no hypothesis on
real endpoints: the endpoint case is discharged by `endpoint_realTwoBlocks`. -/
theorem J_nonempty_realTwoBlocks [Fintype Item] (value : Set Item → ℝ) (dummy : Item)
    (B : Set Item) (hne : B.Nonempty) (hB : realTwoBlocks dummy B) :
    (Set.Icc
      (sInf (value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧ realTwoBlocks dummy deleted}))
      (sSup (value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧ realTwoBlocks dummy deleted}))).Nonempty :=
  J_nonempty_of_twoIntervals value (realTwoBlocks dummy) dummy
    (fun C hC => ignoreDummy_realTwoBlocks dummy C hC) (endpoint_realTwoBlocks dummy) B hne hB


end BalancedFairDivision.Addendum.IdenticalHeadlineEndpointDelete
