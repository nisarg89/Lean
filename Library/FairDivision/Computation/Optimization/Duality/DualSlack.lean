import FairDivision.Computation.Optimization.Duality.BalancedDual
import FairDivision.Finite.Fractional

/-!
# Nonnegative complementary slacks for balanced allocations

The optional extra row item creates a row slack in addition to the usual
edge slacks. These definitions match the dual-gap decomposition used in the
mixed-manna manuscript.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The extra mass of an integral bundle above the lower balanced size. -/
def rowExtra {n m : ℕ} (A : Allocation n m) (i : Fin n) : ℝ :=
  ((bundle A i).card : ℝ) - ((m / n : ℕ) : ℝ)

/-- A balanced integral bundle has zero or one extra item. -/
theorem rowExtra_zero_or_one {n m : ℕ} (A : Allocation n m)
    (hA : IsBalanced A) (i : Fin n) :
    rowExtra A i = 0 ∨ rowExtra A i = 1 := by
  rcases hA i with h | h
  · left
    simp [rowExtra, h]
  · unfold upperSize at h
    split_ifs at h with hmod
    · left
      simp [rowExtra, h]
    · right
      simp [rowExtra, h]

/-- Unused dual capacity for the optional extra row item. -/
def rowSlack {n m : ℕ} (A : Allocation n m)
    (ξ : Fin n → ℝ) (i : Fin n) : ℝ :=
  max (ξ i) 0 - rowExtra A i * ξ i

theorem rowSlack_nonneg {n m : ℕ} (A : Allocation n m)
    (hA : IsBalanced A) (ξ : Fin n → ℝ) (i : Fin n) :
    0 ≤ rowSlack A ξ i := by
  rcases rowExtra_zero_or_one A hA i with h | h
  · simp [rowSlack, h]
  · simp [rowSlack, h]

/-- Slack in the dual inequality for a particular agent-item pair. -/
def edgeSlack {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α ξ : Fin n → ℝ) (p : Fin m → ℝ) (i : Fin n) (g : Fin m) : ℝ :=
  ξ i + p g - α i * v i g

theorem edgeSlack_nonneg {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (hd : DualFeasible v α ξ p) (i : Fin n) (g : Fin m) :
    0 ≤ edgeSlack v α ξ p i g := by
  exact sub_nonneg.mpr (hd i g)


/-- Summing item prices over the bundles counts every item once. -/
theorem sum_bundle_prices {n m : ℕ} (A : Allocation n m)
    (p : Fin m → ℝ) :
    (∑ i : Fin n, ∑ g ∈ bundle A i, p g) = ∑ g : Fin m, p g := by
  classical
  simp only [bundle, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- A constant row potential is counted once per item in its bundle. -/
theorem sum_bundle_row_potentials {n m : ℕ} (A : Allocation n m)
    (ξ : Fin n → ℝ) :
    (∑ i : Fin n, ∑ g ∈ bundle A i, ξ i) =
      ∑ i : Fin n, ((bundle A i).card : ℝ) * ξ i := by
  simp [mul_comm]

/-- Bundlewise weighted value equals the welfare of the indicator matrix. -/
theorem sum_bundle_weighted_values {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ) (A : Allocation n m) :
    (∑ i : Fin n, ∑ g ∈ bundle A i, α i * v i g) =
      weightedWelfare v α (integralFractional A) := by
  simp [weightedWelfare, additiveValue, Finset.mul_sum]

/-- The sum of assigned-edge slacks is the price and row-potential
revenue minus integral welfare. -/
theorem sum_edge_slack {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : Allocation n m) :
    (∑ i : Fin n, ∑ g ∈ bundle A i, edgeSlack v α ξ p i g) =
      (∑ i : Fin n, ((bundle A i).card : ℝ) * ξ i) +
      (∑ g : Fin m, p g) -
      weightedWelfare v α (integralFractional A) := by
  calc
    (∑ i : Fin n, ∑ g ∈ bundle A i, edgeSlack v α ξ p i g) =
        (∑ i : Fin n, ∑ g ∈ bundle A i, ξ i) +
        (∑ i : Fin n, ∑ g ∈ bundle A i, p g) -
        (∑ i : Fin n, ∑ g ∈ bundle A i, α i * v i g) := by
      simp only [edgeSlack, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = _ := by
      rw [sum_bundle_row_potentials, sum_bundle_prices,
        sum_bundle_weighted_values]

/-- Summed row slack is the dual row allowance minus the actual row charges. -/
theorem sum_row_slack {n m : ℕ} (A : Allocation n m)
    (ξ : Fin n → ℝ) :
    (∑ i : Fin n, rowSlack A ξ i) =
      (∑ i : Fin n, (((m / n : ℕ) : ℝ) * ξ i + max (ξ i) 0)) -
      (∑ i : Fin n, ((bundle A i).card : ℝ) * ξ i) := by
  calc
    (∑ i : Fin n, rowSlack A ξ i) =
        (∑ i : Fin n,
          ((((m / n : ℕ) : ℝ) * ξ i + max (ξ i) 0) -
            ((bundle A i).card : ℝ) * ξ i)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold rowSlack rowExtra
      ring
    _ = _ := by rw [Finset.sum_sub_distrib]

/-- Exact dual-gap decomposition into nonnegative assigned-edge and row slacks. -/
theorem balanced_dual_gap_eq {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : Allocation n m) :
    balancedDualObjective ξ p -
      weightedWelfare v α (integralFractional A) =
      (∑ i : Fin n, ∑ g ∈ bundle A i, edgeSlack v α ξ p i g) +
      (∑ i : Fin n, rowSlack A ξ i) := by
  rw [sum_edge_slack, sum_row_slack]
  unfold balancedDualObjective
  ring

/-- If integral primal welfare meets a feasible dual value, every assigned
edge and row slack vanishes. -/
theorem complementary_slackness {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : Allocation n m) (hA : IsBalanced A)
    (hd : DualFeasible v α ξ p)
    (heq : balancedDualObjective ξ p =
      weightedWelfare v α (integralFractional A)) :
    (∀ i : Fin n, ∀ g ∈ bundle A i, edgeSlack v α ξ p i g = 0) ∧
      ∀ i : Fin n, rowSlack A ξ i = 0 := by
  let E : ℝ := ∑ i : Fin n, ∑ g ∈ bundle A i, edgeSlack v α ξ p i g
  let R : ℝ := ∑ i : Fin n, rowSlack A ξ i
  have hEnonneg : 0 ≤ E := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro g _
    exact edgeSlack_nonneg v α ξ p hd i g
  have hRnonneg : 0 ≤ R := by
    apply Finset.sum_nonneg
    intro i _
    exact rowSlack_nonneg A hA ξ i
  have hsum : E + R = 0 := by
    have hgap := balanced_dual_gap_eq v α ξ p A
    rw [heq, sub_self] at hgap
    exact hgap.symm
  have hEzero : E = 0 := by linarith
  have hRzero : R = 0 := by linarith
  constructor
  · intro i g hg
    have houter (j : Fin n) :
        0 ≤ ∑ h ∈ bundle A j, edgeSlack v α ξ p j h := by
      apply Finset.sum_nonneg
      intro h _
      exact edgeSlack_nonneg v α ξ p hd j h
    have hEiLe : (∑ h ∈ bundle A i, edgeSlack v α ξ p i h) ≤ E :=
      Finset.single_le_sum (fun j _ => houter j) (Finset.mem_univ i)
    have hEiZero : (∑ h ∈ bundle A i, edgeSlack v α ξ p i h) = 0 := by
      have hEiNonneg := houter i
      linarith
    have hgle : edgeSlack v α ξ p i g ≤
        ∑ h ∈ bundle A i, edgeSlack v α ξ p i h :=
      Finset.single_le_sum (fun h _ => edgeSlack_nonneg v α ξ p hd i h) hg
    have hg0 := edgeSlack_nonneg v α ξ p hd i g
    linarith
  · intro i
    have hle : rowSlack A ξ i ≤ R :=
      Finset.single_le_sum (fun j _ => rowSlack_nonneg A hA ξ j)
        (Finset.mem_univ i)
    have hnonneg := rowSlack_nonneg A hA ξ i
    linarith

/-- At primal--dual equality, short rows have nonpositive potentials and
long rows have nonnegative potentials. -/
theorem complementary_row_signs {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : Allocation n m) (hA : IsBalanced A)
    (hd : DualFeasible v α ξ p)
    (heq : balancedDualObjective ξ p =
      weightedWelfare v α (integralFractional A)) :
    (∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0) ∧
      ∀ i : Fin n, rowExtra A i = 1 → 0 ≤ ξ i := by
  have hslack := (complementary_slackness v α ξ p A hA hd heq).2
  constructor
  · intro i hi
    have hz := hslack i
    unfold rowSlack at hz
    rw [hi] at hz
    simp only [zero_mul, sub_zero] at hz
    have hle := le_max_left (ξ i) 0
    linarith
  · intro i hi
    have hz := hslack i
    unfold rowSlack at hz
    rw [hi] at hz
    simp only [one_mul] at hz
    have hle := le_max_right (ξ i) 0
    linarith

/-- Weak duality for an integral balanced allocation. -/
theorem integral_welfare_le_balancedDual {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (A : Allocation n m) (hA : IsBalanced A)
    (hd : DualFeasible v α ξ p) :
    weightedWelfare v α (integralFractional A) ≤
      balancedDualObjective ξ p :=
  weightedWelfare_le_balancedDual v α ξ p _
    (balanced_integral_fractional A hA) hd

end FairDivision.Optimization
