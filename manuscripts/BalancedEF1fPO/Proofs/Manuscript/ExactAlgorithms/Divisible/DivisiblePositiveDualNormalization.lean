import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisiblePositiveDualExistence

/-!
# Normalizing positive welfare weights for divisible assignments

A positive common scale preserves dual feasibility and support-edge equality.
Normalization makes the welfare weights sum to one, as required by the
fixed-agent comparison-face search.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Normalize a positive tight dual by the sum of its welfare weights. -/
theorem normalize_positive_divisible_dual {n m : ℕ}
    (hn : 0 < n) (v x : Fin n → Fin m → ℝ)
    (α ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (hα : ∀ i, 0 < α i)
    (hd : Optimization.DualFeasible v α ξ p)
    (htight : ∀ i g, x i g ≠ 0 → α i * v i g = ξ i + p g) :
    ∃ β ζ : Fin n → ℝ, ∃ q : Fin m → ℝ,
      (∀ i, 0 < β i) ∧
      (∑ i : Fin n, β i) = 1 ∧
      Optimization.DualFeasible v β ζ q ∧
      (∀ i g, x i g ≠ 0 → β i * v i g = ζ i + q g) := by
  classical
  let s : ℝ := ∑ i : Fin n, α i
  let i₀ : Fin n := ⟨0, hn⟩
  have hs : 0 < s :=
    Finset.sum_pos (fun i _ => hα i) ⟨i₀, Finset.mem_univ i₀⟩
  let β : Fin n → ℝ := fun i => α i / s
  let ζ : Fin n → ℝ := fun i => ξ i / s
  let q : Fin m → ℝ := fun g => p g / s
  refine ⟨β, ζ, q, ?_, ?_, ?_, ?_⟩
  · intro i
    exact div_pos (hα i) hs
  · dsimp [β]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hs)
  · intro i g
    have h := div_le_div_of_nonneg_right (hd i g) (le_of_lt hs)
    dsimp [β, ζ, q]
    calc
      (α i / s) * v i g = (α i * v i g) / s := by ring
      _ ≤ (ξ i + p g) / s := h
      _ = ξ i / s + p g / s := by ring
  · intro i g hx
    have h := congrArg (fun t : ℝ => t / s) (htight i g hx)
    dsimp [β, ζ, q]
    calc
      (α i / s) * v i g = (α i * v i g) / s := by ring
      _ = (ξ i + p g) / s := h
      _ = ξ i / s + p g / s := by ring

/-- Every Pareto-optimal equal-mass divisible allocation has a normalized
positive tight dual attaining the exact primal objective. -/
theorem exists_normalized_positive_divisible_dual_of_pareto {n m : ℕ}
    (hn : 0 < n) (v x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x) (hpo : IsDivisiblePO v x) :
    ∃ β ζ : Fin n → ℝ, ∃ q : Fin m → ℝ,
      (∀ i, 0 < β i) ∧
      (∑ i : Fin n, β i) = 1 ∧
      Optimization.DualFeasible v β ζ q ∧
      (∀ i g, x i g ≠ 0 → β i * v i g = ζ i + q g) ∧
      Optimization.weightedWelfare v β x = divisibleDualObjective ζ q := by
  obtain ⟨α, ξ, p, hα, hd, htight⟩ :=
    exists_positive_divisible_dual_of_pareto v x hx hpo
  obtain ⟨β, ζ, q, hβ, hsum, hd', htight'⟩ :=
    normalize_positive_divisible_dual hn v x α ξ p hα hd htight
  exact ⟨β, ζ, q, hβ, hsum, hd', htight',
    divisible_welfare_eq_dual_of_supported v β ζ q x hx htight'⟩

end FairDivision.FE
