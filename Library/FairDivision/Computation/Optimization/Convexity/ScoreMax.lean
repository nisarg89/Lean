import FairDivision.Computation.Optimization.Prefixes.PrefixPotential
import FairDivision.Finite.BalancedExistence
import FairDivision.Finite.Fractional

/-!
# Maximizers of the perturbed balanced score

At fixed weights and prices, the score maximizes weighted welfare plus a
small price-prefix perturbation over the finite set of balanced allocations.
A fixed allocation's winning region is closed when weights and prices vary
continuously.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Weighted welfare with the price-prefix perturbation. -/
noncomputable def balancedScore {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (p : Fin m → ℝ) (eps : ℝ) (A : Allocation n m) : ℝ :=
  weightedWelfare v α (integralFractional A) +
    eps * pricePrefixPotential p A

/-- The finite candidate set for score optimization. -/
noncomputable def balancedAllocations (n m : ℕ) :
    Finset (Allocation n m) :=
  by
    classical
    exact Finset.univ.filter IsBalanced

/-- An allocation maximizes the perturbed score among balanced allocations. -/
def IsScoreMax {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (p : Fin m → ℝ) (eps : ℝ) (A : Allocation n m) : Prop :=
  IsBalanced A ∧ ∀ B : Allocation n m, IsBalanced B →
    balancedScore v α p eps B ≤ balancedScore v α p eps A

/-- A perturbed-score maximizer exists for every positive agent count. -/
theorem exists_balancedScore_max {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (p : Fin m → ℝ) (eps : ℝ) :
    ∃ A : Allocation n m, IsScoreMax v α p eps A := by
  classical
  have hnonempty : (balancedAllocations n m).Nonempty := by
    obtain ⟨A, hA⟩ := FairDivision.exists_balanced_allocation n m hn
    exact ⟨A, by simp [balancedAllocations, hA]⟩
  obtain ⟨A, hA, hmax⟩ :=
    Finset.exists_max_image (balancedAllocations n m)
      (balancedScore v α p eps) hnonempty
  have hAbal : IsBalanced A := by
    simpa [balancedAllocations] using hA
  refine ⟨A, hAbal, ?_⟩
  intro B hB
  exact hmax B (by simp [balancedAllocations, hB])

/-- The score of a fixed allocation is continuous in continuous weights and
prices. -/
theorem balancedScore_continuous
    {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ) (p : Θ → Fin m → ℝ)
    (hα : ∀ i, Continuous (fun θ => α θ i))
    (hp : ∀ g, Continuous (fun θ => p θ g))
    (eps : ℝ) (A : Allocation n m) :
    Continuous (fun θ => balancedScore v (α θ) (p θ) eps A) := by
  have hwelfare : Continuous (fun θ =>
      weightedWelfare v (α θ) (integralFractional A)) := by
    unfold weightedWelfare
    exact continuous_finsetSum _ (fun i _ =>
      (hα i).mul continuous_const)
  have hprice : Continuous p := continuous_pi hp
  unfold balancedScore
  exact hwelfare.add
    (continuous_const.mul ((pricePrefixPotential_continuous A).comp hprice))

/-- A fixed allocation's score-maximizing parameter region is closed. -/
theorem isClosed_balancedScore_winner
    {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ) (p : Θ → Fin m → ℝ)
    (hα : ∀ i, Continuous (fun θ => α θ i))
    (hp : ∀ g, Continuous (fun θ => p θ g))
    (eps : ℝ) (A : Allocation n m) :
    IsClosed {θ | IsScoreMax v (α θ) (p θ) eps A} := by
  classical
  by_cases hA : IsBalanced A
  · have hclosed (B : Allocation n m) :
        IsClosed {θ : Θ | IsBalanced B →
          balancedScore v (α θ) (p θ) eps B ≤
            balancedScore v (α θ) (p θ) eps A} := by
      by_cases hB : IsBalanced B
      · simpa [hB] using isClosed_le
          (balancedScore_continuous v α p hα hp eps B)
          (balancedScore_continuous v α p hα hp eps A)
      · simp [hB]
    have hall : IsClosed {θ : Θ | ∀ B : Allocation n m,
        IsBalanced B →
          balancedScore v (α θ) (p θ) eps B ≤
            balancedScore v (α θ) (p θ) eps A} := by
      simpa only [Set.setOf_forall] using isClosed_iInter hclosed
    simpa [IsScoreMax, hA] using hall
  · simp [IsScoreMax, hA]

end FairDivision.Optimization
