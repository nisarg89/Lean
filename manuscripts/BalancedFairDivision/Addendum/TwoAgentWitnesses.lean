import BalancedFairDivision.Addendum.Definitions
import FairDivision.Finite.SmallInstances

/-! Discrete witness lemmas for the two-agent protocol. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum

/-- The width-`q` window starting at `t`. The two bundles are this set and its
complement in `Fin m`. -/
def window (m q t : ℕ) : Finset (Fin m) := itemInterval m t (t + q)

theorem window_hasAtMostIntervals (m q t : ℕ) : HasAtMostIntervals 1 (window m q t) := by
  refine ⟨{(t, t + q)}, by simp, ?_⟩
  simp [window]

theorem compl_window_hasAtMostIntervals (m q t : ℕ) :
    HasAtMostIntervals 2 (Finset.univ \ window m q t) := by
  refine ⟨{(0, t), (t + q, m)}, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · ext g
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton]
    simp only [exists_eq_or_imp, exists_eq_left, window, itemInterval,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have := g.isLt
    omega

/-- The comparison of the two intersections selects a valid endpoint,
including when the intersection values tie. -/
theorem selected_adjacent_values_bracket (a b c d x y : ℝ) (hab : a ≤ b) (hdc : d ≤ c) :
    if y ≤ x then (min a x ≤ max b y ∧ min b y ≤ max a x) else
    (min c x ≤ max d y ∧ min d y ≤ max c x) := by
  have h₁ : min a x ≤ max b y := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  have h₂ : min d y ≤ max c x := (min_le_left _ _).trans (hdc.trans (le_max_left _ _))
  by_cases h : y ≤ x
  · rw [ite_eq_left h]
    exact ⟨h₁, (min_le_right _ _).trans (h.trans (le_max_right _ _))⟩
  · rw [ite_eq_right h]
    exact ⟨(min_le_right _ _).trans ((le_of_not_ge h).trans (le_max_right _ _)), h₂⟩

/-- An adjacent pair with opposite weak comparisons admits cut-and-choose at
one endpoint. The shared values `x,y` are the same-side intersection values. -/
theorem adjacent_values_bracket (a b c d x y : ℝ) (hab : a ≤ b) (hdc : d ≤ c) :
    (min a x ≤ max b y ∧ min b y ≤ max a x) ∨
    (min c x ≤ max d y ∧ min d y ≤ max c x) := by
  have h := selected_adjacent_values_bracket a b c d x y hab hdc
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- At most one item per agent suffices for every valuation, with the empty set
as the only residual witness needed. -/
theorem exists_balanced_connected_small {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (v : Fin n → Finset (Fin m) → ℝ) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected 1 A ∧
      IsEFkkWithWitnesses 1 (fun S => S = ∅) v A := by
  let A := injectiveAllocation hm
  have hinj : Function.Injective A := by
    intro a b hab
    exact Fin.ext (congrArg (fun g : Fin n => g.val) hab)
  have hcard := bundle_card_le_one_of_injective A hinj
  refine ⟨A, injectiveAllocation_balanced hn hm,
    fun i => hasAtMostIntervals_of_card_le (hcard i), ?_⟩
  intro i j
  exact ⟨bundle A i, bundle A j, ⟨Finset.Subset.rfl, hcard i⟩,
    ⟨Finset.Subset.rfl, hcard j⟩, Finset.sdiff_self _, Finset.sdiff_self _,
    by simp⟩

end FairDivision.BF.Addendum
