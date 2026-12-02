import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Basic

/-! Nonemptiness of `J(B)` for `thm:items-identical` (TeX proof: "Deleting the dummy or a real
endpoint shows that the interval is nonempty"). `J(B)` is the interval between the least and
greatest values of the admissible one-element deletions of `B`. `dummy` is the dummy
coordinate, and `ignoreDummy` says that adding or removing the dummy does not change the
two-interval property. The real-endpoint case is the hypothesis `endpoint`: it is the TeX's
claim that a two-interval set without a dummy has an admissible one-element deletion, which
this abstract predicate does not encode. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineJNonempty

/-- For an augmented set `B` with nonempty real part and at most two real intervals, the
interval `J(B)` (between the least and greatest values of the admissible one-element
deletions) is nonempty. -/
theorem J_nonempty_of_twoIntervals {Item : Type*} [Fintype Item]
    (value : Set Item → ℝ) (twoIntervals : Set Item → Prop) (dummy : Item)
    (ignoreDummy : ∀ C : Set Item, dummy ∉ C → (twoIntervals (insert dummy C) ↔ twoIntervals C))
    (endpoint : ∀ B : Set Item, dummy ∉ B → B.Nonempty → twoIntervals B →
      ∃ e ∈ B, twoIntervals (B \ {e}))
    (B : Set Item) (hne : B.Nonempty) (hB : twoIntervals B) :
    (Set.Icc
      (sInf (value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧ twoIntervals deleted}))
      (sSup (value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧ twoIntervals deleted}))).Nonempty := by
  have hfinite : (value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧ twoIntervals deleted}).Finite := by
    refine Set.Finite.image value (Set.Finite.subset (Set.finite_range fun e : Item => B \ {e})
      ?_)
    rintro deleted ⟨e, _, hdel, _⟩
    exact ⟨e, hdel.symm⟩
  have hdeletion : ∃ e ∈ B, twoIntervals (B \ {e}) := by
    by_cases hd : dummy ∈ B
    · refine ⟨dummy, hd, ?_⟩
      have hnot : dummy ∉ B \ {dummy} := fun h => h.2 rfl
      have hins : insert dummy (B \ {dummy}) = B :=
        (Set.insert_sdiff_singleton).trans (Set.insert_eq_of_mem hd)
      exact (ignoreDummy (B \ {dummy}) hnot).mp (by rw [hins]; exact hB)
    · exact endpoint B hd hne hB
  obtain ⟨e, he, hdel⟩ := hdeletion
  have hmem : value (B \ {e}) ∈ value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧
      twoIntervals deleted} := ⟨B \ {e}, ⟨e, he, rfl, hdel⟩, rfl⟩
  have hnonempty : (value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧ twoIntervals deleted}).Nonempty :=
    ⟨_, hmem⟩
  exact Set.nonempty_Icc.mpr (csInf_le_csSup hnonempty hfinite.bddBelow hfinite.bddAbove)


end BalancedFairDivision.Addendum.IdenticalHeadlineJNonempty
