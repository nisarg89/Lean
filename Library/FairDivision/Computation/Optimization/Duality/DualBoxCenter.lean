import FairDivision.Computation.Optimization.Duality.DualBoxConvex

/-!
# A common strictly feasible point for the boxed dual

The midpoint of the box has a uniform margin of at least one in every
dual inequality when weights lie in `[0,1]`.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The common box radius used for dual regularization. -/
def dualBoxRadius {n m : ℕ} (v : Fin n → Fin m → ℝ) : ℝ :=
  4 * valueL1Bound v + 1

/-- The common interior point of the dual box. -/
noncomputable def dualBoxCenter {n m : ℕ} (v : Fin n → Fin m → ℝ) :
    DualPoint n m :=
  ((fun _ => dualBoxRadius v / 2),
    (fun _ => dualBoxRadius v / 2))

/-- The interior point is feasible at every unit-bounded nonnegative weight. -/
theorem dualBoxCenter_mem {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) :
    dualBoxCenter v ∈ dualFeasibleBox v α (dualBoxRadius v) := by
  have hV := valueL1Bound_nonneg v
  have hV' := weighted_value_abs_le_valueL1Bound v α hα
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change |dualBoxRadius v / 2| ≤ dualBoxRadius v
    have hpos : 0 < dualBoxRadius v := by
      unfold dualBoxRadius
      linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ dualBoxRadius v / 2)]
    linarith
  · intro g
    change |dualBoxRadius v / 2| ≤ dualBoxRadius v
    have hpos : 0 < dualBoxRadius v := by
      unfold dualBoxRadius
      linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ dualBoxRadius v / 2)]
    linarith
  · intro i g
    have hv := (abs_le.mp (hV' i g)).2
    change α i * v i g ≤ dualBoxRadius v / 2 + dualBoxRadius v / 2
    unfold dualBoxRadius
    linarith

/-- Every dual inequality at the box midpoint has margin at least one. -/
theorem dualBoxCenter_margin {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1)
    (i : Fin n) (g : Fin m) :
    α i * v i g + 1 ≤
      (dualBoxCenter v).1 i + (dualBoxCenter v).2 g := by
  have hv := (abs_le.mp
    (weighted_value_abs_le_valueL1Bound v α hα i g)).2
  have hV := valueL1Bound_nonneg v
  simp only [dualBoxCenter, dualBoxRadius]
  linarith

end FairDivision.Optimization
