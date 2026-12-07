import FairDivision.Computation.Optimization.Convexity.Welfare
import FairDivision.Computation.Optimization.Duality.BalancedDual

/-!
# Supported faces of the equal-mass divisible allocation polytope

This isolates the optimality calculation in Section 5 of the FE manuscript.
A feasible allocation supported only on tight pairs of a positive welfare
weight and dual price system is Pareto optimal within the equal-mass polytope.
No algorithmic or bit-complexity claim is made in this module.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The equal-mass fractional allocation polytope `P_div`. -/
def IsEqualMassFractional {n m : ℕ} (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ i g, 0 ≤ x i g) ∧
  (∀ g, ∑ i : Fin n, x i g = 1) ∧
  (∀ i, ∑ g : Fin m, x i g = (m : ℝ) / (n : ℝ))

/-- Exact envy-freeness for a fractional additive allocation. -/
def IsDivisibleEF {n m : ℕ} (v x : Fin n → Fin m → ℝ) : Prop :=
  ∀ i j : Fin n,
    (∑ g : Fin m, x j g * v i g) ≤ fractionalValue v x i

/-- Pareto optimality inside the equal-mass divisible polytope. -/
def IsDivisiblePO {n m : ℕ} (v x : Fin n → Fin m → ℝ) : Prop :=
  ∀ y : Fin n → Fin m → ℝ, IsEqualMassFractional y →
    ¬ ((∀ i : Fin n, fractionalValue v x i ≤ fractionalValue v y i) ∧
      ∃ i : Fin n, fractionalValue v x i < fractionalValue v y i)

/-- The objective of the assignment dual with exact row mass `m/n`. -/
noncomputable def divisibleDualObjective {n m : ℕ} (ξ : Fin n → ℝ)
    (p : Fin m → ℝ) : ℝ :=
  (∑ g : Fin m, p g) +
    ∑ i : Fin n, ((m : ℝ) / (n : ℝ)) * ξ i

/-- Weak duality for the exact-mass transportation polytope. -/
theorem divisible_weak_duality {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) (hx : IsEqualMassFractional x)
    (hd : Optimization.DualFeasible v α ξ p) :
    Optimization.weightedWelfare v α x ≤ divisibleDualObjective ξ p := by
  have hterm (i : Fin n) (g : Fin m) :
      (α i * v i g) * x i g ≤ (ξ i + p g) * x i g :=
    mul_le_mul_of_nonneg_right (hd i g) (hx.1 i g)
  calc
    Optimization.weightedWelfare v α x =
        ∑ i : Fin n, ∑ g : Fin m, (α i * v i g) * x i g := by
      simp only [Optimization.weightedWelfare, fractionalValue, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ ≤ ∑ i : Fin n, ∑ g : Fin m, (ξ i + p g) * x i g := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro g _
      exact hterm i g
    _ = (∑ i : Fin n, ξ i * (∑ g : Fin m, x i g)) +
          ∑ g : Fin m, p g * (∑ i : Fin n, x i g) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
    _ = divisibleDualObjective ξ p := by
      have hsum :
          (∑ i : Fin n, ξ i * ((m : ℝ) / (n : ℝ))) =
            ∑ i : Fin n, ((m : ℝ) / (n : ℝ)) * ξ i := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp only [divisibleDualObjective, hx.2.1, hx.2.2, mul_one]
      rw [hsum]
      ring

/-- A feasible allocation using only tight agent-item pairs attains the
exact-mass dual bound. -/
theorem divisible_welfare_eq_dual_of_supported {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) (hx : IsEqualMassFractional x)
    (hsupport : ∀ i g, x i g ≠ 0 → α i * v i g = ξ i + p g) :
    Optimization.weightedWelfare v α x = divisibleDualObjective ξ p := by
  have hterm (i : Fin n) (g : Fin m) :
      (α i * v i g) * x i g = (ξ i + p g) * x i g := by
    by_cases hzero : x i g = 0
    · simp [hzero]
    · rw [hsupport i g hzero]
  calc
    Optimization.weightedWelfare v α x =
        ∑ i : Fin n, ∑ g : Fin m, (α i * v i g) * x i g := by
      simp only [Optimization.weightedWelfare, fractionalValue, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = ∑ i : Fin n, ∑ g : Fin m, (ξ i + p g) * x i g := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro g _
      exact hterm i g
    _ = (∑ i : Fin n, ξ i * (∑ g : Fin m, x i g)) +
          ∑ g : Fin m, p g * (∑ i : Fin n, x i g) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
    _ = divisibleDualObjective ξ p := by
      have hsum :
          (∑ i : Fin n, ξ i * ((m : ℝ) / (n : ℝ))) =
            ∑ i : Fin n, ((m : ℝ) / (n : ℝ)) * ξ i := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp only [divisibleDualObjective, hx.2.1, hx.2.2, mul_one]
      rw [hsum]
      ring

/-- The supported-face LP's output is Pareto optimal when its face has
strictly positive supporting welfare weights. -/
theorem divisiblePO_of_supported {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) (hx : IsEqualMassFractional x)
    (hα : ∀ i, 0 < α i)
    (hd : Optimization.DualFeasible v α ξ p)
    (hsupport : ∀ i g, x i g ≠ 0 → α i * v i g = ξ i + p g) :
    IsDivisiblePO v x := by
  have hmax (y : Fin n → Fin m → ℝ) (hy : IsEqualMassFractional y) :
      Optimization.weightedWelfare v α y ≤ Optimization.weightedWelfare v α x := by
    calc
      _ ≤ divisibleDualObjective ξ p := divisible_weak_duality v α ξ p y hy hd
      _ = Optimization.weightedWelfare v α x :=
        (divisible_welfare_eq_dual_of_supported v α ξ p x hx hsupport).symm
  intro y hy himprovement
  obtain ⟨hweak, i, hstrict⟩ := himprovement
  have hlt : Optimization.weightedWelfare v α x <
      Optimization.weightedWelfare v α y := by
    unfold Optimization.weightedWelfare
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (hweak j) (le_of_lt (hα j))
    · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hstrict (hα i)⟩
  exact (not_lt_of_ge (hmax y hy)) hlt

/-- The recipient set determined by a pair of welfare weights and row
potentials, expressed without choosing a tie-breaking order. -/
def IsSupportedFace {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α ξ : Fin n → ℝ) (x : Fin n → Fin m → ℝ) : Prop :=
  ∀ i g, x i g ≠ 0 →
    ∀ j : Fin n, α j * v j g - ξ j ≤ α i * v i g - ξ i

/-- Each item price is the greatest adjusted weighted value. -/
def divisibleSupportingPrice {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ) : Fin m → ℝ :=
  fun g => (Finset.univ : Finset (Fin n)).sup'
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i => α i * v i g - ξ i)

/-- The maximum-adjusted-value prices satisfy every dual constraint. -/
theorem divisibleSupportingPrice_dualFeasible {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ) :
    Optimization.DualFeasible v α ξ
      (divisibleSupportingPrice hn v α ξ) := by
  intro i g
  have hle : α i * v i g - ξ i ≤
      divisibleSupportingPrice hn v α ξ g := by
    exact Finset.le_sup' (fun j => α j * v j g - ξ j)
      (Finset.mem_univ i)
  linarith

/-- A pair used on a supported face is tight at the maximum-adjusted-value
price. -/
theorem divisibleSupportingPrice_tight {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (x : Fin n → Fin m → ℝ)
    (hsupport : IsSupportedFace v α ξ x)
    (i : Fin n) (g : Fin m) (hx : x i g ≠ 0) :
    α i * v i g = ξ i + divisibleSupportingPrice hn v α ξ g := by
  have hmax : divisibleSupportingPrice hn v α ξ g =
      α i * v i g - ξ i := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro j _
      exact hsupport i g hx j
    · exact Finset.le_sup' (fun j => α j * v j g - ξ j)
        (Finset.mem_univ i)
  linarith

/-- The exact mathematical correctness of the supported-face LP: any
balanced, envy-free solution using the face's permitted pairs is PO. -/
theorem divisibleEFPO_of_supportedFace {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℝ)
    (α ξ : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x)
    (hef : IsDivisibleEF v x)
    (hsupport : IsSupportedFace v α ξ x) :
    IsDivisibleEF v x ∧ IsDivisiblePO v x := by
  refine ⟨hef, ?_⟩
  exact divisiblePO_of_supported v α ξ
    (divisibleSupportingPrice hn v α ξ) x hx hα
    (divisibleSupportingPrice_dualFeasible hn v α ξ)
    (divisibleSupportingPrice_tight hn v α ξ x hsupport)

end FairDivision.FE
