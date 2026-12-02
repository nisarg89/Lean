import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lattice

/-! Step of `thm:items-identical` (TeX proof, "For two such sets differing by one exchange,
their intersection is obtainable from each by exactly one deletion ... Its real value belongs
to both `J`-intervals"). Here `value` is the `v`-value of a set, `twoIntervals` marks the
sets with at most two real intervals, and `J(B)` is the interval between the least and
greatest values of the admissible one-element deletions of `B`. The at-most-two-intervals
property of the intersection is taken as the hypothesis `hcore`, which is the realizability
input supplied by the face-restricted candidate sets. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineIntersectionJ

/-- If `B₁` and `B₂` differ by one exchange, `B₁ = I ∪ {a}` and `B₂ = I ∪ {b}` with
`I = B₁ ∩ B₂`, and `I` has at most two intervals, then the value of `I` lies in both
`J(B₁)` and `J(B₂)`. -/
theorem inter_value_mem_J_of_exchange {Item : Type*} [Fintype Item]
    (value : Set Item → ℝ) (twoIntervals : Set Item → Prop)
    (B₁ B₂ : Set Item) (a b : Item)
    (hB₁ : B₁ = insert a (B₁ ∩ B₂)) (ha : a ∉ B₁ ∩ B₂)
    (hB₂ : B₂ = insert b (B₁ ∩ B₂)) (hb : b ∉ B₁ ∩ B₂)
    (hcore : twoIntervals (B₁ ∩ B₂)) :
    value (B₁ ∩ B₂) ∈ Set.Icc
        (sInf (value '' {deleted | ∃ e ∈ B₁, deleted = B₁ \ {e} ∧ twoIntervals deleted}))
        (sSup (value '' {deleted | ∃ e ∈ B₁, deleted = B₁ \ {e} ∧ twoIntervals deleted})) ∧
      value (B₁ ∩ B₂) ∈ Set.Icc
        (sInf (value '' {deleted | ∃ e ∈ B₂, deleted = B₂ \ {e} ∧ twoIntervals deleted}))
        (sSup (value '' {deleted | ∃ e ∈ B₂, deleted = B₂ \ {e} ∧ twoIntervals deleted})) := by
  have deleteA : B₁ \ {a} = B₁ ∩ B₂ := by
    conv_lhs => rw [hB₁]
    ext x
    by_cases hx : x = a
    · subst hx
      simp [ha]
    · simp [hx]
  have deleteB : B₂ \ {b} = B₁ ∩ B₂ := by
    conv_lhs => rw [hB₂]
    ext x
    by_cases hx : x = b
    · subst hx
      simp [hb]
    · simp [hx]
  have finiteImage : ∀ B : Set Item,
      (value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧ twoIntervals deleted}).Finite := by
    intro B
    refine Set.Finite.image value (Set.Finite.subset (Set.finite_range fun e : Item => B \ {e})
      ?_)
    rintro deleted ⟨e, _, hdel, _⟩
    exact ⟨e, hdel.symm⟩
  have memJ : ∀ B : Set Item, ∀ e ∈ B, B \ {e} = B₁ ∩ B₂ → twoIntervals (B₁ ∩ B₂) →
      value (B₁ ∩ B₂) ∈ Set.Icc
        (sInf (value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧ twoIntervals deleted}))
        (sSup (value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧ twoIntervals deleted})) := by
    intro B e he hdel htwo
    have hmem : value (B₁ ∩ B₂) ∈ value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧
        twoIntervals deleted} := ⟨B₁ ∩ B₂, ⟨e, he, hdel.symm, hdel ▸ htwo⟩, rfl⟩
    exact ⟨csInf_le (finiteImage B).bddBelow hmem, le_csSup (finiteImage B).bddAbove hmem⟩
  exact ⟨memJ B₁ a (hB₁ ▸ Set.mem_insert a _) deleteA hcore,
    memJ B₂ b (hB₂ ▸ Set.mem_insert b _) deleteB hcore⟩


end BalancedFairDivision.Addendum.IdenticalHeadlineIntersectionJ
