import FairDivision.Computation.Optimization.Prefixes.DisjointPrefixEnvelope

/-!
# Shifted prefixes on disjoint finite lists

A candidate from each list remains a candidate of their union even
when the two prefix capacities differ. Equality at equal capacities
then forces the next entry of each list below the last selected entry
of the other.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem disjoint_prefixBest_add_le_union_counts
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X Y : Finset α) (hXY : Disjoint X Y)
    (a b : ℕ) :
    finitePrefixBest u X a + finitePrefixBest u Y b ≤
      finitePrefixBest u (X ∪ Y) (a + b) := by
  obtain ⟨S, hS, hSval⟩ :=
    Finset.exists_mem_eq_sup' (finitePrefixCandidates_nonempty X a)
      (fun S => ∑ x ∈ S, u x)
  obtain ⟨T, hT, hTval⟩ :=
    Finset.exists_mem_eq_sup' (finitePrefixCandidates_nonempty Y b)
      (fun T => ∑ x ∈ T, u x)
  have hScand : S ⊆ X ∧ S.card ≤ a := by
    simpa [finitePrefixCandidates] using hS
  have hTcand : T ⊆ Y ∧ T.card ≤ b := by
    simpa [finitePrefixCandidates] using hT
  have hST : Disjoint S T :=
    Finset.disjoint_of_subset_left hScand.1
      (Finset.disjoint_of_subset_right hTcand.1 hXY)
  have hU : S ∪ T ∈ finitePrefixCandidates (X ∪ Y) (a + b) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · exact Finset.union_subset_union hScand.1 hTcand.1
    · rw [Finset.card_union_of_disjoint hST]
      omega
  change finitePrefixBest u X a = (∑ x ∈ S, u x) at hSval
  change finitePrefixBest u Y b = (∑ x ∈ T, u x) at hTval
  rw [hSval, hTval]
  calc
    (∑ x ∈ S, u x) + (∑ x ∈ T, u x) =
        ∑ x ∈ S ∪ T, u x := (Finset.sum_union hST).symm
    _ ≤ finitePrefixBest u (X ∪ Y) (a + b) := by
      unfold finitePrefixBest
      rw [Finset.le_sup'_iff]
      exact ⟨S ∪ T, hU, le_rfl⟩

/-- Equality at a combined even prefix gives the two interlacing
inequalities for the separate prefix increments. -/
theorem prefix_increment_interlace_of_disjoint_union_eq
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X Y : Finset α) (hXY : Disjoint X Y)
    (k : ℕ)
    (heq : finitePrefixBest u (X ∪ Y) (2 * (k + 1)) =
      finitePrefixBest u X (k + 1) +
        finitePrefixBest u Y (k + 1)) :
    finitePrefixBest u X (k + 2) -
        finitePrefixBest u X (k + 1) ≤
      finitePrefixBest u Y (k + 1) - finitePrefixBest u Y k ∧
    finitePrefixBest u Y (k + 2) -
        finitePrefixBest u Y (k + 1) ≤
      finitePrefixBest u X (k + 1) - finitePrefixBest u X k := by
  have hleft := disjoint_prefixBest_add_le_union_counts
    u X Y hXY (k + 2) k
  have hright := disjoint_prefixBest_add_le_union_counts
    u X Y hXY k (k + 2)
  have hcardleft : k + 2 + k = 2 * (k + 1) := by omega
  have hcardright : k + (k + 2) = 2 * (k + 1) := by omega
  rw [hcardleft, heq] at hleft
  rw [hcardright, heq] at hright
  constructor <;> linarith

end FairDivision.Optimization
