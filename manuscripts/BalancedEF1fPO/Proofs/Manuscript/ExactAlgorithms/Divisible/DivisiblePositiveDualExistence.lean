import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisiblePositiveDualCertificate
import FairDivision.Computation.Optimization.Convexity.FiniteNonnegativePerturbation

/-!
# Positive welfare support and a tight dual for Pareto divisible allocations

An infeasible finite positive-dual system would yield a signed tangent flow.
A sufficiently small positive step along that flow stays in the equal-mass
transportation polytope and strictly Pareto-improves the allocation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- An equal-mass Pareto allocation admits strictly positive supporting
weights and an exact tight assignment dual. -/
theorem exists_positive_divisible_dual_of_pareto {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x)
    (hpo : IsDivisiblePO v x) :
    ∃ α ξ : Fin n → ℝ, ∃ p : Fin m → ℝ,
      (∀ i, 0 < α i) ∧
      Optimization.DualFeasible v α ξ p ∧
      (∀ i g, x i g ≠ 0 → α i * v i g = ξ i + p g) := by
  classical
  apply divisiblePositiveDual_of_feasible v x
  by_contra hfeas
  obtain ⟨u, hu⟩ :=
    (finite_theorem_of_alternative (divisiblePositiveDualA v x)
      (divisiblePositiveDualB (n := n) (m := m))).mp hfeas
  let d := divisibleCertificateDirection x u
  have hd_zero (ig : Fin n × Fin m)
      (hzero : x ig.1 ig.2 = 0) : 0 ≤ d ig.1 ig.2 :=
    divisibleCertificateDirection_nonneg_of_zero x u hu.1 ig.1 ig.2 hzero
  obtain ⟨ε, hε, hnonneg⟩ :=
    exists_positive_orthant_step
      (fun ig : Fin n × Fin m => x ig.1 ig.2)
      (fun ig : Fin n × Fin m => d ig.1 ig.2)
      (fun ig => hx.1 ig.1 ig.2) hd_zero
  let y : Fin n → Fin m → ℝ := fun i g => x i g + ε * d i g
  have hy : IsEqualMassFractional y := by
    refine ⟨(fun i g => hnonneg (i, g)), ?_, ?_⟩
    · intro g
      dsimp [y]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx.2.1 g, divisibleCertificateDirection_column_sum v x u hu g]
      ring
    · intro i
      dsimp [y]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx.2.2 i, divisibleCertificateDirection_row_sum v x u hu i]
      ring
  have hgain (i : Fin n) :
      fractionalValue v y i - fractionalValue v x i = ε * u (.inl i) := by
    unfold fractionalValue
    dsimp [y]
    simp only [add_mul, Finset.sum_add_distrib]
    have hsum :
        (∑ g : Fin m, (ε * d i g) * v i g) =
          ε * ∑ g : Fin m, d i g * v i g := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    rw [hsum, divisibleCertificateDirection_value_gain v x u hu i]
    ring
  have hweak (i : Fin n) : fractionalValue v x i ≤ fractionalValue v y i := by
    have hu_i := hu.1 (.inl i)
    have hgain_i := hgain i
    nlinarith [mul_nonneg (le_of_lt hε) hu_i]
  have hpositive : 0 < ∑ i : Fin n, u (.inl i) := by
    simpa [divisiblePositiveDualB, Fintype.sum_sum_type]
      using hu.2.2
  have hsome : ∃ i : Fin n, 0 < u (.inl i) := by
    by_contra hall
    push_neg at hall
    have hsum_nonpos : (∑ i : Fin n, u (.inl i)) ≤ 0 :=
      Finset.sum_nonpos (fun i _ => hall i)
    exact (not_lt_of_ge hsum_nonpos) hpositive
  obtain ⟨i, hi⟩ := hsome
  have hstrict : fractionalValue v x i < fractionalValue v y i := by
    have hgain_i := hgain i
    nlinarith [mul_pos hε hi]
  exact hpo y hy ⟨hweak, i, hstrict⟩

/-- The positive support and tight dual attain the same exact-mass objective. -/
theorem exists_positive_divisible_optimal_dual_of_pareto {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x) (hpo : IsDivisiblePO v x) :
    ∃ α ξ : Fin n → ℝ, ∃ p : Fin m → ℝ,
      (∀ i, 0 < α i) ∧
      Optimization.DualFeasible v α ξ p ∧
      Optimization.weightedWelfare v α x = divisibleDualObjective ξ p := by
  obtain ⟨α, ξ, p, hα, hd, htight⟩ :=
    exists_positive_divisible_dual_of_pareto v x hx hpo
  exact ⟨α, ξ, p, hα, hd,
    divisible_welfare_eq_dual_of_supported v α ξ p x hx htight⟩

end FairDivision.FE
