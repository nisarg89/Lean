import FairDivision.Computation.Optimization.Prices.FairnessResidual

/-!
# Exact residual bounds from arbitrarily small tolerances

Balanced integral allocations form a finite type. If one qualifying
allocation exists for every positive tolerance, some fixed qualifying
allocation has a nonpositive residual for all agent pairs. The proof
minimizes the largest residual over the finite candidate set.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A finite feasible set turns arbitrarily small scalar upper bounds into
one exact nonpositive upper bound. -/
theorem finite_approximation_becomes_exact
    {ι : Type*} [Fintype ι] (P : ι → Prop) (r : ι → ℝ)
    (happrox : ∀ γ : ℝ, 0 < γ → ∃ a : ι, P a ∧ r a ≤ γ) :
    ∃ a : ι, P a ∧ r a ≤ 0 := by
  classical
  let S : Finset ι := Finset.univ.filter P
  obtain ⟨a₀, hP₀, _⟩ := happrox 1 one_pos
  have hS : S.Nonempty := ⟨a₀, by simp [S, hP₀]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S r hS
  have hPa : P a := by simpa [S] using ha
  by_cases hr : r a ≤ 0
  · exact ⟨a, hPa, hr⟩
  · have hrpos : 0 < r a := lt_of_not_ge hr
    obtain ⟨b, hPb, hrb⟩ := happrox (r a / 2) (by linarith)
    have hle := hmin b (by simp [S, hPb])
    linarith

/-- Arbitrarily small uniform bounds on every fairness residual give a
single allocation with all residuals nonpositive. `P` can include fPO or
any other property retained throughout the approximations. -/
theorem exists_exact_residual_of_arbitrary_tolerance {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (P : BalancedAllocation n m → Prop)
    (happrox : ∀ γ : ℝ, 0 < γ →
      ∃ A : BalancedAllocation n m,
        P A ∧ ∀ i j : Fin n,
          fairnessResidual hn hmn v A i j ≤ γ) :
    ∃ A : BalancedAllocation n m,
      P A ∧ ∀ i j : Fin n,
        fairnessResidual hn hmn v A i j ≤ 0 := by
  classical
  let t : Fin n := ⟨0, hn⟩
  let pairs : Finset (Fin n × Fin n) := Finset.univ
  have hpairs : pairs.Nonempty := ⟨(t, t), Finset.mem_univ _⟩
  let r (A : BalancedAllocation n m) : ℝ :=
    pairs.sup' hpairs (fun ij => fairnessResidual hn hmn v A ij.1 ij.2)
  have hscalar : ∀ γ : ℝ, 0 < γ →
      ∃ A : BalancedAllocation n m, P A ∧ r A ≤ γ := by
    intro γ hγ
    obtain ⟨A, hPA, hres⟩ := happrox γ hγ
    refine ⟨A, hPA, ?_⟩
    dsimp [r]
    rw [Finset.sup'_le_iff]
    intro ij _
    exact hres ij.1 ij.2
  obtain ⟨A, hPA, hr⟩ := finite_approximation_becomes_exact P r hscalar
  refine ⟨A, hPA, ?_⟩
  intro i j
  have hle : fairnessResidual hn hmn v A i j ≤ r A := by
    dsimp [r]
    exact Finset.le_sup' (fun ij => fairnessResidual hn hmn v A ij.1 ij.2)
      (Finset.mem_univ (i, j))
  exact le_trans hle hr

end FairDivision.Optimization
