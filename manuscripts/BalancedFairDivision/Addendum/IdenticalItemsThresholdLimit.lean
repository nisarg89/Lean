import BalancedFairDivision.Topology.PreferenceScores.ApproximateLimit

set_option autoImplicit false

namespace FairDivision.BF.Addendum.IdenticalItemsThresholdLimit

/-- If a finite family of allocations admits deletion-interval witnesses arbitrarily
close to a common threshold, one allocation admits a common exact witness. The
approximate allocation and the approximate common threshold may both vary. -/
theorem exists_common_deletion_threshold {Allocation : Type*} {n : ℕ}
    (candidates : Finset Allocation) (lower upper : Allocation → Fin n → ℝ)
    (happrox : ∀ η : ℝ, 0 < η → ∃ allocation ∈ candidates,
      ∃ threshold : ℝ, ∃ localThreshold : Fin n → ℝ,
        (∀ agent, localThreshold agent ∈ Set.Icc (lower allocation agent)
          (upper allocation agent)) ∧
        (∀ agent, |localThreshold agent - threshold| ≤ η)) :
    ∃ allocation ∈ candidates, ∃ threshold : ℝ,
      ∀ agent, threshold ∈ Set.Icc (lower allocation agent) (upper allocation agent) := by
  classical
  by_cases hn : 0 < n
  · let _ : TopologicalSpace Allocation := ⊥
    let _ : DiscreteTopology Allocation := ⟨rfl⟩
    let valid := candidates.filter (fun allocation => ∀ agent,
      lower allocation agent ≤ upper allocation agent)
    let value (allocation : Allocation) (owner other : Fin n) : ℝ :=
      if owner = other then upper allocation owner else lower allocation other
    obtain ⟨allocation, hmem, hcompare⟩ := exists_exact_comparisons_of_approximate hn
      (valid : Set Allocation) valid.finite_toSet.isCompact value
      (fun _ _ => continuous_of_discreteTopology) (by
        intro ε hε
        obtain ⟨allocation, hmem, threshold, localThreshold, hinterval, hnear⟩ :=
          happrox (ε / 3) (by linarith)
        have hvalid : allocation ∈ valid := Finset.mem_filter.mpr
          ⟨hmem, fun agent => (hinterval agent).1.trans (hinterval agent).2⟩
        refine ⟨allocation, hvalid, ?_⟩
        intro owner other
        by_cases same : owner = other
        · subst other
          linarith
        · simp [value, same]
          linarith [(hinterval other).1, (hinterval owner).2,
            (abs_le.mp (hnear other)).2, (abs_le.mp (hnear owner)).1])
    change allocation ∈ valid at hmem
    obtain ⟨hmem, hvalid⟩ := Finset.mem_filter.mp hmem
    obtain ⟨best, _, hbest⟩ := Finset.exists_max_image Finset.univ (lower allocation)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨allocation, hmem, lower allocation best, fun agent => ⟨?_, ?_⟩⟩
    · exact hbest agent (Finset.mem_univ agent)
    · by_cases same : agent = best
      · subst agent
        exact hvalid best
      · simpa [value, same] using hcompare agent best
  · obtain ⟨allocation, hmem, threshold, _, _, _⟩ := happrox 1 zero_lt_one
    exact ⟨allocation, hmem, threshold, fun agent => (hn (Nat.zero_lt_of_lt agent.isLt)).elim⟩


end FairDivision.BF.Addendum.IdenticalItemsThresholdLimit
