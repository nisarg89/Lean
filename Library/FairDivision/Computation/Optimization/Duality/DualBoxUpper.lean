import FairDivision.Computation.Optimization.Duality.DualBoxGraph

/-!
# Upper hemicontinuity from a fixed compact box and a closed graph

For a compact parameter space, the projection of the closed graph inside
the common box is compact. This gives the closed-set characterization of
upper hemicontinuity.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The boxed dual feasible correspondence is upper hemicontinuous on a
compact parameter space. -/
theorem dualFeasibleBox_upperHemicontinuous
    {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [T2Space Θ]
    {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ)
    (hα : ∀ i, Continuous (fun θ => α θ i)) (M : ℝ) :
    UpperHemicontinuous (fun θ => dualFeasibleBox v (α θ) M) := by
  let K : Θ → Set (DualPoint n m) :=
    fun θ => dualFeasibleBox v (α θ) M
  have hgraph : IsClosed {q : Θ × DualPoint n m | q.2 ∈ K q.1} :=
    dualFeasibleBox_closedGraph v α hα M
  let lo : DualPoint n m := (fun _ => -M, fun _ => -M)
  let hi : DualPoint n m := (fun _ => M, fun _ => M)
  have hbox : IsCompact (Set.univ ×ˢ Set.Icc lo hi) :=
    (isCompact_univ : IsCompact (Set.univ : Set Θ)).prod
      (isCompact_Icc : IsCompact (Set.Icc lo hi))
  rw [upperHemicontinuous_iff_isClosed_compl_preimage_Iic_compl]
  intro u hu
  let S : Set (Θ × DualPoint n m) :=
    {q | q.2 ∈ K q.1 ∧ q.2 ∈ u}
  have hSclosed : IsClosed S := by
    exact hgraph.inter (hu.preimage continuous_snd)
  have hSsub : S ⊆ Set.univ ×ˢ Set.Icc lo hi := by
    intro q hq
    obtain ⟨hξ, hp, _⟩ := hq.1
    refine ⟨Set.mem_univ _, ?_⟩
    constructor
    · constructor
      · intro i
        exact (abs_le.mp (hξ i)).1
      · intro g
        exact (abs_le.mp (hp g)).1
    · constructor
      · intro i
        exact (abs_le.mp (hξ i)).2
      · intro g
        exact (abs_le.mp (hp g)).2
  have hScompact : IsCompact S :=
    hbox.of_isClosed_subset hSclosed hSsub
  have himage : IsClosed (Prod.fst '' S) :=
    (hScompact.image continuous_fst).isClosed
  have heq : ((fun θ => dualFeasibleBox v (α θ) M) ⁻¹'
      Set.Iic uᶜ)ᶜ = Prod.fst '' S := by
    ext θ
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic,
      Set.mem_image]
    constructor
    · intro h
      have hnonempty : (K θ ∩ u).Nonempty := by
        by_contra hempty
        apply h
        intro z hz
        have hzu : z ∉ u := by
          intro hzu
          exact hempty ⟨z, hz, hzu⟩
        exact hzu
      obtain ⟨z, hz, hzu⟩ := hnonempty
      exact ⟨(θ, z), ⟨hz, hzu⟩, rfl⟩
    · rintro ⟨q, hq, hqθ⟩ hsubset
      have hqK : q.2 ∈ dualFeasibleBox v (α θ) M := by
        simpa [K, ← hqθ] using hq.1
      exact (hsubset hqK) hq.2
  rw [heq]
  exact himage

end FairDivision.Optimization
