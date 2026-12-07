import FairDivision.Computation.Optimization.Duality.BalancedStandardForm
import FairDivision.Computation.Optimization.Convexity.Welfare

/-!
# Strong duality for the balanced assignment standard form

The finite LP theorem supplies a nonnegative multiplier for each of the four
inequality families. This module first obtains those multipliers at a
weighted-welfare maximum. The next bridge converts them into item prices
and row potentials.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Standard-form dual multipliers exist at the fractional optimum. -/
theorem exists_balanced_standard_dual {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ) :
    ∃ xopt : Fin n → Fin m → ℝ,
      IsBalancedFractional xopt ∧
      (∀ y : Fin n → Fin m → ℝ, IsBalancedFractional y →
        weightedWelfare v α y ≤ weightedWelfare v α xopt) ∧
      ∃ u : BalancedRow n m → ℝ,
        (∀ row, 0 ≤ u row) ∧
        (∀ j : Fin n × Fin m,
          ∑ row : BalancedRow n m,
            u row * balancedStandardA n m row j ≤
              balancedStandardC v α j) ∧
        -weightedWelfare v α xopt ≤
          ∑ row : BalancedRow n m,
            u row * balancedStandardB n m row := by
  obtain ⟨xopt, hxopt, hmax⟩ :=
    exists_weighted_fractional_max hn v α
  let zopt : Fin n × Fin m → ℝ := fun j => xopt j.1 j.2
  have hzopt :
      (∀ row : BalancedRow n m,
        balancedStandardB n m row ≤
          ∑ j : Fin n × Fin m,
            balancedStandardA n m row j * zopt j) ∧
      (∀ j : Fin n × Fin m, 0 ≤ zopt j) := by
    apply (balancedStandardFeasible_iff zopt).mpr
    simpa [zopt] using hxopt
  have hfeas : ∃ z : Fin n × Fin m → ℝ,
      (∀ row : BalancedRow n m,
        balancedStandardB n m row ≤
          ∑ j : Fin n × Fin m,
            balancedStandardA n m row j * z j) ∧
      (∀ j : Fin n × Fin m, 0 ≤ z j) :=
    ⟨zopt, hzopt⟩
  have hbound : ∀ z : Fin n × Fin m → ℝ,
      (∀ row : BalancedRow n m,
        balancedStandardB n m row ≤
          ∑ j : Fin n × Fin m,
            balancedStandardA n m row j * z j) →
      (∀ j : Fin n × Fin m, 0 ≤ z j) →
      -weightedWelfare v α xopt ≤
        ∑ j : Fin n × Fin m, balancedStandardC v α j * z j := by
    intro z hA hz
    have hx : IsBalancedFractional (fun i g => z (i, g)) :=
      (balancedStandardFeasible_iff z).mp ⟨hA, hz⟩
    have hmaxz := hmax (fun i g => z (i, g)) hx
    rw [balancedStandard_cost_eq_neg_welfare]
    linarith
  obtain ⟨u, hunonneg, hcol, hval⟩ :=
    lp_strong_duality_finite (balancedStandardA n m)
      (balancedStandardB n m) (balancedStandardC v α)
      (-weightedWelfare v α xopt) hfeas hbound
  exact ⟨xopt, hxopt, hmax, u, hunonneg, hcol, hval⟩

/-- Item price induced by the two column-inequality multipliers. -/
def priceOfMultiplier {n m : ℕ} (u : BalancedRow n m → ℝ)
    (g : Fin m) : ℝ :=
  u (.inl (.inr g)) - u (.inl (.inl g))

/-- Row potential induced by the two row-bound multipliers. -/
def potentialOfMultiplier {n m : ℕ} (u : BalancedRow n m → ℝ)
    (i : Fin n) : ℝ :=
  u (.inr (.inr i)) - u (.inr (.inl i))

/-- The standard dual column inequality is the negative of the
price-potential inequality at the corresponding agent-item pair. -/
theorem standard_dual_column_eq {n m : ℕ}
    (u : BalancedRow n m → ℝ) (i : Fin n) (g : Fin m) :
    (∑ row : BalancedRow n m,
      u row * balancedStandardA n m row (i, g)) =
      -(potentialOfMultiplier u i + priceOfMultiplier u g) := by
  simp [Fintype.sum_sum_type, balancedStandardA,
    potentialOfMultiplier, priceOfMultiplier]
  ring

/-- The standard dual value is the negative price-potential objective,
with the upper-row multiplier in place of its minimized positive part. -/
theorem standard_dual_value_eq {n m : ℕ}
    (u : BalancedRow n m → ℝ) :
    (∑ row : BalancedRow n m,
      u row * balancedStandardB n m row) =
      -((∑ g : Fin m, priceOfMultiplier u g) +
        (∑ i : Fin n,
          (((m / n : ℕ) : ℝ) * potentialOfMultiplier u i +
            u (.inr (.inr i))))) := by
  simp [Fintype.sum_sum_type, balancedStandardB,
    potentialOfMultiplier, priceOfMultiplier,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  ring

/-- A nonnegative upper-row multiplier dominates the positive part of
its signed row potential. -/
theorem potential_posPart_le_upper {n m : ℕ}
    (u : BalancedRow n m → ℝ) (hu : ∀ row, 0 ≤ u row)
    (i : Fin n) :
    max (potentialOfMultiplier u i) 0 ≤ u (.inr (.inr i)) := by
  unfold potentialOfMultiplier
  apply max_le
  · linarith [hu (.inr (.inl i))]
  · exact hu (.inr (.inr i))

/-- Standard-form dual feasibility implies feasibility of the manuscript's
price-potential dual. -/
theorem manuscript_dual_feasible_of_standard {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (u : BalancedRow n m → ℝ)
    (hcol : ∀ j : Fin n × Fin m,
      (∑ row : BalancedRow n m,
        u row * balancedStandardA n m row j) ≤
          balancedStandardC v α j) :
    DualFeasible v α (potentialOfMultiplier u) (priceOfMultiplier u) := by
  intro i g
  have h := hcol (i, g)
  rw [standard_dual_column_eq] at h
  simp only [balancedStandardC] at h
  linarith

/-- The minimized positive-part dual objective is no larger than the
negative standard-form dual value. -/
theorem manuscript_dual_value_le_standard {n m : ℕ}
    (u : BalancedRow n m → ℝ) (hu : ∀ row, 0 ≤ u row) :
    balancedDualObjective (potentialOfMultiplier u)
        (priceOfMultiplier u) ≤
      -(∑ row : BalancedRow n m,
        u row * balancedStandardB n m row) := by
  rw [standard_dual_value_eq]
  simp only [neg_neg]
  unfold balancedDualObjective
  have hsum :
      (∑ i : Fin n,
        (((m / n : ℕ) : ℝ) * potentialOfMultiplier u i +
          max (potentialOfMultiplier u i) 0)) ≤
      (∑ i : Fin n,
        (((m / n : ℕ) : ℝ) * potentialOfMultiplier u i +
          u (.inr (.inr i)))) := by
    apply Finset.sum_le_sum
    intro i _
    linarith [potential_posPart_le_upper u hu i]
  linarith

/-- Strong duality in the exact price-potential formulation of the
mixed-manna manuscript. Signed values and arbitrary weights are allowed. -/
theorem exists_balanced_dual_optimum {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ) :
    ∃ xopt : Fin n → Fin m → ℝ,
      IsBalancedFractional xopt ∧
      (∀ y : Fin n → Fin m → ℝ, IsBalancedFractional y →
        weightedWelfare v α y ≤ weightedWelfare v α xopt) ∧
      ∃ ξ : Fin n → ℝ, ∃ p : Fin m → ℝ,
        DualFeasible v α ξ p ∧
        balancedDualObjective ξ p = weightedWelfare v α xopt := by
  obtain ⟨xopt, hxopt, hmax, u, hu, hcol, hval⟩ :=
    exists_balanced_standard_dual hn v α
  let ξ : Fin n → ℝ := potentialOfMultiplier u
  let p : Fin m → ℝ := priceOfMultiplier u
  have hd : DualFeasible v α ξ p :=
    manuscript_dual_feasible_of_standard v α u hcol
  have hdualLe : balancedDualObjective ξ p ≤
      weightedWelfare v α xopt := by
    have hupper := manuscript_dual_value_le_standard u hu
    linarith
  have hweak := weightedWelfare_le_balancedDual v α ξ p xopt hxopt hd
  exact ⟨xopt, hxopt, hmax, ξ, p, hd,
    le_antisymm hdualLe hweak⟩

end FairDivision.Optimization
