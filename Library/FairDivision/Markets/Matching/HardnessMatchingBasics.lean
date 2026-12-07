import FairDivision.Definitions

/-!
# Matching-market predicates for FE Section 4

The hardness proof starts from square matching markets. Each good has unit
supply and every agent receives mass one. These definitions keep that exact
row quota explicit, independently of the more general balanced polytope used
in the existence proof. Later files connect the mathematical reduction to a
rational search problem and a costed PPAD reduction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A square fractional matching allocation is doubly stochastic. -/
def IsMatchingFractional {A : ℕ} (x : Fin A → Fin A → ℝ) : Prop :=
  (∀ i g, 0 ≤ x i g) ∧
  (∀ i, ∑ g : Fin A, x i g = 1) ∧
  (∀ g, ∑ i : Fin A, x i g = 1)

/-- Utility to agent `i` of the bundle assigned to agent `j`. -/
def crossValue {A : ℕ} (w x : Fin A → Fin A → ℝ)
    (i j : Fin A) : ℝ :=
  ∑ g : Fin A, x j g * w i g

/-- Additive envy error in the square matching market. -/
def AdditiveEF {A : ℕ} (e : ℝ) (w x : Fin A → Fin A → ℝ) : Prop :=
  ∀ i j : Fin A, crossValue w x i j - crossValue w x i i ≤ e

/-- No feasible fractional allocation can improve every agent strictly. -/
def IsMatchingPO {A : ℕ} (w x : Fin A → Fin A → ℝ) : Prop :=
  IsMatchingFractional x ∧
  ∀ y : Fin A → Fin A → ℝ, IsMatchingFractional y →
    ¬ ((∀ i : Fin A, crossValue w x i i ≤ crossValue w y i i) ∧
      ∃ i : Fin A, crossValue w x i i < crossValue w y i i)

/-- The paper's bound `t*(x) ≤ b`, stated without a supremum: every feasible
alternative has some agent whose improvement is at most `b`. -/
def CommonImprovementAtMost {A : ℕ} (b : ℝ)
    (w x : Fin A → Fin A → ℝ) : Prop :=
  ∀ y : Fin A → Fin A → ℝ, IsMatchingFractional y →
    ∃ i : Fin A, crossValue w y i i - crossValue w x i i ≤ b

/-- Shifting every value by a constant adds that constant to the value of
any unit-mass bundle. -/
theorem crossValue_add_const {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (i j : Fin A) (c : ℝ)
    (hrow : ∑ g : Fin A, x j g = 1) :
    crossValue (fun a g => w a g + c) x i j = crossValue w x i j + c := by
  simp only [crossValue, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hrow, one_mul]

/-- Positive scaling multiplies every bundle value. -/
theorem crossValue_mul_const {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (i j : Fin A) (c : ℝ) :
    crossValue (fun a g => c * w a g) x i j = c * crossValue w x i j := by
  simp only [crossValue, mul_left_comm, Finset.mul_sum]

/-- Under unit row quotas, a uniform value shift preserves all pairwise
envy differences. -/
theorem envyDifference_add_const {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (i j : Fin A) (c : ℝ)
    (hrow : ∀ k, ∑ g : Fin A, x k g = 1) :
    crossValue (fun a g => w a g + c) x i j -
        crossValue (fun a g => w a g + c) x i i =
      crossValue w x i j - crossValue w x i i := by
  rw [crossValue_add_const w x i j c (hrow j),
    crossValue_add_const w x i i c (hrow i)]
  ring

/-- Uniform shifts preserve the exact fractional Pareto comparison relation. -/
theorem matchingPO_add_const_iff {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (c : ℝ) :
    IsMatchingPO (fun i g => w i g + c) x ↔ IsMatchingPO w x := by
  constructor
  · rintro ⟨hx, hpo⟩
    refine ⟨hx, ?_⟩
    intro y hy ⟨hweak, i, hstrict⟩
    apply hpo y hy
    constructor
    · intro j
      rw [crossValue_add_const w x j j c (hx.2.1 j),
        crossValue_add_const w y j j c (hy.2.1 j)]
      simpa only [add_comm] using add_le_add_right (hweak j) c
    · refine ⟨i, ?_⟩
      rw [crossValue_add_const w x i i c (hx.2.1 i),
        crossValue_add_const w y i i c (hy.2.1 i)]
      simpa only [add_comm] using add_lt_add_right hstrict c
  · rintro ⟨hx, hpo⟩
    refine ⟨hx, ?_⟩
    intro y hy ⟨hweak, i, hstrict⟩
    apply hpo y hy
    constructor
    · intro j
      have hw := hweak j
      rw [crossValue_add_const w x j j c (hx.2.1 j),
        crossValue_add_const w y j j c (hy.2.1 j)] at hw
      exact (add_le_add_iff_right c).mp hw
    · refine ⟨i, ?_⟩
      rw [crossValue_add_const w x i i c (hx.2.1 i),
        crossValue_add_const w y i i c (hy.2.1 i)] at hstrict
      exact (add_lt_add_iff_right c).mp hstrict

end FairDivision.FE.Hardness
