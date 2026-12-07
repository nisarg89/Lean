import FairDivision.Computation.Optimization.Prices.FairnessFlow
import FairDivision.Computation.Optimization.Convexity.SimplexRegularizedDual

/-!
# Closed KKM label sets

A simplex point has label `i` if some perturbed-score maximizer makes
agent `i` a minimum-divergence agent. For a fixed allocation, both winning
and minimum-divergence conditions are closed; a finite union over balanced
allocations gives a closed label set. Every point has at least one label.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The set of simplex weights at which agent `i` has a minimum-divergence
witness among the score-maximizing balanced allocations. -/
def kkmLabelSet {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma eps : ℝ)
    (z : stdSimplex ℝ (Fin n) → DualPoint n m)
    (i : Fin n) : Set (stdSimplex ℝ (Fin n)) :=
  {w | ∃ A : BalancedAllocation n m,
    IsScoreMax v (simplexWeights rho w) (z w).2 eps A.1 ∧
      ∀ k : Fin n,
        fairnessDivergence hn hmn v rho gamma A w i ≤
          fairnessDivergence hn hmn v rho gamma A w k}

/-- Each KKM label set is closed when the regularized dual selection is
continuous. -/
theorem kkmLabelSet_isClosed {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma eps : ℝ)
    (z : stdSimplex ℝ (Fin n) → DualPoint n m)
    (hz : Continuous z) (i : Fin n) :
    IsClosed (kkmLabelSet hn hmn v rho gamma eps z i) := by
  classical
  have hp (g : Fin m) :
      Continuous (fun w : stdSimplex ℝ (Fin n) => (z w).2 g) :=
    (continuous_apply g).comp (continuous_snd.comp hz)
  have hclosed (A : BalancedAllocation n m) :
      IsClosed {w : stdSimplex ℝ (Fin n) |
        IsScoreMax v (simplexWeights rho w) (z w).2 eps A.1 ∧
          ∀ k : Fin n,
            fairnessDivergence hn hmn v rho gamma A w i ≤
              fairnessDivergence hn hmn v rho gamma A w k} := by
    have hwin : IsClosed {w : stdSimplex ℝ (Fin n) |
        IsScoreMax v (simplexWeights rho w) (z w).2 eps A.1} :=
      isClosed_balancedScore_winner v (simplexWeights rho)
        (fun w => (z w).2)
        (fun j => simplexWeights_continuous rho j) hp eps A.1
    have hmin : IsClosed {w : stdSimplex ℝ (Fin n) |
        ∀ k : Fin n,
          fairnessDivergence hn hmn v rho gamma A w i ≤
            fairnessDivergence hn hmn v rho gamma A w k} := by
      simpa only [Set.setOf_forall] using
        (isClosed_iInter fun k : Fin n =>
          isClosed_le
            (fairnessDivergence_continuous hn hmn v rho gamma A i)
            (fairnessDivergence_continuous hn hmn v rho gamma A k))
    exact hwin.inter hmin
  have heq : kkmLabelSet hn hmn v rho gamma eps z i =
      ⋃ A : BalancedAllocation n m,
        {w : stdSimplex ℝ (Fin n) |
          IsScoreMax v (simplexWeights rho w) (z w).2 eps A.1 ∧
            ∀ k : Fin n,
              fairnessDivergence hn hmn v rho gamma A w i ≤
                fairnessDivergence hn hmn v rho gamma A w k} := by
    ext w
    simp [kkmLabelSet]
  rw [heq]
  exact isClosed_iUnion_of_finite hclosed

/-- The KKM label sets cover the simplex. -/
theorem kkmLabelSet_cover {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma eps : ℝ)
    (z : stdSimplex ℝ (Fin n) → DualPoint n m)
    (w : stdSimplex ℝ (Fin n)) :
    ∃ i : Fin n, w ∈ kkmLabelSet hn hmn v rho gamma eps z i := by
  classical
  obtain ⟨A, hA⟩ :=
    exists_balancedScore_max hn v (simplexWeights rho w) (z w).2 eps
  let B : BalancedAllocation n m := ⟨A, hA.1⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin n))
    (fairnessDivergence hn hmn v rho gamma B w)
    Finset.univ_nonempty
  refine ⟨i, B, hA, ?_⟩
  intro k
  exact hmin k (Finset.mem_univ k)

/-- Once the face condition is established, closed-set KKM gives one
simplex point with a minimum-divergence score-maximizer for every agent. -/
theorem exists_common_kkm_witnesses {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma eps : ℝ)
    (z : stdSimplex ℝ (Fin n) → DualPoint n m)
    (hz : Continuous z)
    (hface : ∀ (σ : Finset (Fin n))
      (w : stdSimplex ℝ (Fin n)),
      (∀ i ∉ σ, w.1 i = 0) →
        ∃ i ∈ σ, w ∈ kkmLabelSet hn hmn v rho gamma eps z i) :
    ∃ w : stdSimplex ℝ (Fin n),
      ∀ i : Fin n, ∃ A : BalancedAllocation n m,
        IsScoreMax v (simplexWeights rho w) (z w).2 eps A.1 ∧
          ∀ k : Fin n,
            fairnessDivergence hn hmn v rho gamma A w i ≤
              fairnessDivergence hn hmn v rho gamma A w k := by
  obtain ⟨w, hw⟩ := FairDivision.Topology.kkm_closed_subtype hn
    (fun i => kkmLabelSet hn hmn v rho gamma eps z i)
    (fun i => kkmLabelSet_isClosed hn hmn v rho gamma eps z hz i)
    hface
  refine ⟨w, ?_⟩
  intro i
  exact hw i

end FairDivision.Optimization
