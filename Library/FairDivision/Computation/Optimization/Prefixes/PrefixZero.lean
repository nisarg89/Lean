import FairDivision.Computation.Optimization.Prefixes.PrefixPositive

/-!
# Zero-capacity prefix maxima
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem finitePrefixBest_zero
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) :
    finitePrefixBest u X 0 = 0 := by
  classical
  apply le_antisymm
  · unfold finitePrefixBest
    apply Finset.sup'_le
    intro S hS
    have hCard : S.card ≤ 0 :=
      (Finset.mem_filter.mp hS).2
    have hEmpty : S = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCard)
    simp [hEmpty]
  · unfold finitePrefixBest
    rw [Finset.le_sup'_iff]
    exact ⟨∅, by simp [finitePrefixCandidates], by simp⟩

end FairDivision.Optimization
