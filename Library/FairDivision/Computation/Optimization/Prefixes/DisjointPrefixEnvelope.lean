import FairDivision.Computation.Optimization.Prefixes.PrefixEnvelope

/-!
# Prefix maxima over a disjoint union

Two independently chosen prefixes of length `k` form a feasible
combined prefix of length `2k` when the underlying copy sets are
disjoint.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The combined prefix maximum dominates the sum of two disjoint
sets' separate prefix maxima. -/
theorem disjoint_prefixBest_add_le_union
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X Y : Finset α) (hXY : Disjoint X Y)
    (k : ℕ) :
    finitePrefixBest u X k + finitePrefixBest u Y k ≤
      finitePrefixBest u (X ∪ Y) (2 * k) := by
  obtain ⟨S, hS, hSval⟩ :=
    Finset.exists_mem_eq_sup' (finitePrefixCandidates_nonempty X k)
      (fun S => ∑ x ∈ S, u x)
  obtain ⟨T, hT, hTval⟩ :=
    Finset.exists_mem_eq_sup' (finitePrefixCandidates_nonempty Y k)
      (fun T => ∑ x ∈ T, u x)
  have hScand : S ⊆ X ∧ S.card ≤ k := by
    simpa [finitePrefixCandidates] using hS
  have hTcand : T ⊆ Y ∧ T.card ≤ k := by
    simpa [finitePrefixCandidates] using hT
  have hST : Disjoint S T :=
    Finset.disjoint_of_subset_left hScand.1
      (Finset.disjoint_of_subset_right hTcand.1 hXY)
  have hU : S ∪ T ∈ finitePrefixCandidates (X ∪ Y) (2 * k) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · exact Finset.union_subset_union hScand.1 hTcand.1
    · rw [Finset.card_union_of_disjoint hST]
      omega
  change finitePrefixBest u X k = (∑ x ∈ S, u x) at hSval
  change finitePrefixBest u Y k = (∑ x ∈ T, u x) at hTval
  rw [hSval, hTval]
  calc
    (∑ x ∈ S, u x) + (∑ x ∈ T, u x) =
        ∑ x ∈ S ∪ T, u x := (Finset.sum_union hST).symm
    _ ≤ finitePrefixBest u (X ∪ Y) (2 * k) := by
          unfold finitePrefixBest
          rw [Finset.le_sup'_iff]
          exact ⟨S ∪ T, hU, le_rfl⟩

end FairDivision.Optimization
