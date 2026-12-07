import FairDivision.Computation.Optimization.Convexity.FiniteTheoremAlternative
import Mathlib.Tactic

/-!
# Finite active-cone normal representation

This is the Farkas step of the manuscript's exact-QP KKT argument. If a
real vector `g` has nonnegative pairing with every direction satisfying
the active homogeneous inequalities `A d ≥ 0`, then `g` is a nonnegative
combination of the active row normals. The only external mathematical input
is the project's already compiled finite theorem of the alternative.

The directional condition itself must still be derived from real QP
optimality and the short-feasible-segment argument. This file does not
assert that missing step. This theorem and its focused axiom audit compile with only standard Lean axioms.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Finite Farkas normal-cone extraction for the active QP inequalities.
The `hcone` premise is the directional first-order optimality condition. -/
theorem finite_active_cone_normal
    {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R]
    (A : R → V → ℝ) (g : V → ℝ)
    (hcone : ∀ d : V → ℝ,
      (∀ r : R, 0 ≤ ∑ j : V, A r j * d j) →
        0 ≤ ∑ j : V, g j * d j) :
    ∃ μ : R → ℝ,
      (∀ r, 0 ≤ μ r) ∧
        ∀ j, g j = ∑ r : R, μ r * A r j := by
  classical
  let A' : (R ⊕ Unit) → V → ℝ
    | Sum.inl r, j => A r j
    | Sum.inr _, j => -g j
  let b' : R ⊕ Unit → ℝ
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  have hno : ¬ FiniteIsFeasible A' b' := by
    rintro ⟨d, hd⟩
    have hactive (r : R) : 0 ≤ ∑ j : V, A r j * d j := by
      simpa [A', b'] using hd (Sum.inl r)
    have hbad : (1 : ℝ) ≤ -∑ j : V, g j * d j := by
      simpa [A', b', neg_mul, Finset.sum_neg_distrib] using
        hd (Sum.inr ())
    have hgood := hcone d hactive
    linarith
  obtain ⟨u, hu⟩ :=
    (finite_theorem_of_alternative A' b').mp hno
  have hobj : 0 < u (Sum.inr ()) := by
    have hpos := hu.2.2
    simpa [b', Fintype.sum_sum_type] using hpos
  have hstat (j : V) :
      (∑ r : R, u (Sum.inl r) * A r j) =
        u (Sum.inr ()) * g j := by
    have hzero := hu.2.1 j
    simp only [A', Fintype.sum_sum_type] at hzero
    simp only [Fintype.sum_unique, mul_neg] at hzero
    linarith
  refine ⟨fun r => u (Sum.inl r) / u (Sum.inr ()), ?_, ?_⟩
  · intro r
    exact div_nonneg (hu.1 (Sum.inl r)) (le_of_lt hobj)
  · intro j
    symm
    calc
      (∑ r : R, (u (Sum.inl r) / u (Sum.inr ())) * A r j) =
          (∑ r : R, u (Sum.inl r) * A r j) /
            u (Sum.inr ()) := by
              calc
                _ = ∑ r : R, (u (Sum.inl r) * A r j) /
                    u (Sum.inr ()) := by
                      apply Finset.sum_congr rfl
                      intro r _
                      ring
                _ = _ := by rw [Finset.sum_div]
      _ = (u (Sum.inr ()) * g j) / u (Sum.inr ()) := by
            rw [hstat j]
      _ = g j := by
            field_simp [ne_of_gt hobj] <;> ring

end FairDivision.FE
