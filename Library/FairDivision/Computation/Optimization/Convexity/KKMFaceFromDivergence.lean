import FairDivision.Computation.Optimization.Convexity.KKMLabels

/-!
# From positive outside divergence to the KKM face condition

The numerical boundary estimate is isolated from the topological step.
Because divergences sum to zero, a minimum-divergence agent has a
nonpositive label. Thus if every agent outside a face has positive
label in every score maximizer, one of the KKM labels belongs to the face.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

private theorem exists_nonpositive_of_sum_zero {n : ℕ}
    (hn : 0 < n) (d : Fin n → ℝ)
    (hsum : (∑ i : Fin n, d i) = 0) :
    ∃ i : Fin n, d i ≤ 0 := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra h
  push_neg at h
  have hpos : 0 < ∑ i : Fin n, d i :=
    Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
  linarith

/-- A positive-divergence estimate for agents outside each simplex face
implies the KKM face condition. -/
theorem kkmFace_of_outside_positive {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma eps : ℝ)
    (z : stdSimplex ℝ (Fin n) → DualPoint n m)
    (hboundary : ∀ (σ : Finset (Fin n))
      (w : stdSimplex ℝ (Fin n)),
      (∀ i ∉ σ, w.1 i = 0) →
        ∀ A : BalancedAllocation n m,
          IsScoreMax v (simplexWeights rho w) (z w).2 eps A.1 →
            ∀ i ∉ σ,
              0 < fairnessDivergence hn hmn v rho gamma A w i) :
    ∀ (σ : Finset (Fin n))
      (w : stdSimplex ℝ (Fin n)),
      (∀ i ∉ σ, w.1 i = 0) →
        ∃ i ∈ σ, w ∈ kkmLabelSet hn hmn v rho gamma eps z i := by
  intro σ w hface
  obtain ⟨i, hi⟩ := kkmLabelSet_cover hn hmn v rho gamma eps z w
  obtain ⟨A, hA, hmin⟩ := hi
  obtain ⟨k, hk⟩ := exists_nonpositive_of_sum_zero hn
    (fairnessDivergence hn hmn v rho gamma A w)
    (sum_fairnessDivergence_eq_zero hn hmn v rho gamma A w)
  have hile : fairnessDivergence hn hmn v rho gamma A w i ≤ 0 :=
    (hmin k).trans hk
  have hiσ : i ∈ σ := by
    by_contra hnot
    have hpos := hboundary σ w hface A hA i hnot
    linarith
  exact ⟨i, hiσ, ⟨A, hA, hmin⟩⟩

end FairDivision.Optimization
