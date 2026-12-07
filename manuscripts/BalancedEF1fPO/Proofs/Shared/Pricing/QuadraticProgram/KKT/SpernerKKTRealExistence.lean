import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTShortSegments

/-!
# Finite real KKT necessity for a diagonal quadratic program

The exact tight-row set supplies the short-feasible-segment premise.
The directional optimality inequality and the compiled finite Farkas
theorem then give nonnegative active multipliers. This theorem is the
real analytic part of the manuscript's QP rationalization argument.
It does not claim existence of an optimum or rational multipliers.

This theorem and its focused axiom audit compile with only standard Lean axioms.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A minimizer of a finite diagonal quadratic over finitely many real
affine halfspaces has a KKT certificate supported on exactly the tight
rows. No constraint qualification is needed for this polyhedral cone. -/
theorem finite_diagonal_kkt_of_real_optimum
    {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R]
    (Q c y : V → ℝ) (A : R → V → ℝ) (b : R → ℝ)
    (hQ : ∀ j, 0 ≤ Q j)
    (hfeasible : ∀ r, b r ≤ ∑ j : V, A r j * y j)
    (hoptimal : ∀ x : V → ℝ,
      (∀ r, b r ≤ ∑ j : V, A r j * x j) →
      finiteDiagonalQuadraticObjective Q c y ≤
        finiteDiagonalQuadraticObjective Q c x) :
    ∃ (active : Finset R) (μ : active → ℝ),
      (∀ r, r ∈ active ↔
        (∑ j : V, A r j * y j) = b r) ∧
      (∀ r, 0 ≤ μ r) ∧
      (∀ j, finiteDiagonalGradient Q c y j =
        ∑ r : active, μ r * A r.1 j) := by
  classical
  let active : Finset R :=
    Finset.univ.filter (fun r =>
      (∑ j : V, A r j * y j) = b r)
  have hactive (r : R) : r ∈ active ↔
      (∑ j : V, A r j * y j) = b r := by
    simp [active]
  have htight : ∀ r ∈ active,
      (∑ j : V, A r j * y j) = b r := by
    intro r hr
    exact (hactive r).mp hr
  have hshort : ∀ d : V → ℝ,
      (∀ r ∈ active, 0 ≤ ∑ j : V, A r j * d j) →
      ∀ ε : ℝ, 0 < ε →
        ∃ t : ℝ, 0 < t ∧ t < ε ∧
          ∀ r, b r ≤ ∑ j : V, A r j * (y j + t * d j) := by
    intro d hd
    exact finite_affine_short_feasible_segments
      A b y d active hfeasible hactive hd
  obtain ⟨μ, hμ, hstation, _⟩ :=
    finite_diagonal_kkt_of_optimal_of_short_segments
      Q c y A b active hQ hfeasible htight hoptimal hshort
  exact ⟨active, μ, hactive, hμ, hstation⟩

end FairDivision.FE
