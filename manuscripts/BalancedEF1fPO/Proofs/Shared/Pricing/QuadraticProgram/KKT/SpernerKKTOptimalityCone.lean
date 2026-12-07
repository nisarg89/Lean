import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTActiveCone
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerFiniteDiagonalKKT

/-!
# From a real quadratic optimum to active-row KKT multipliers

This module isolates the first-order part of the manuscript's exact QP
argument. The finite Farkas theorem extracts multipliers once optimality
implies nonnegative directional derivative on the active cone. The one
remaining geometric premise is `hshort`: every active-cone direction has
arbitrarily short feasible segments. For a finite system of affine rows,
that premise follows by taking the minimum of the positive slack ratios
of all inactive rows. Its formal proof is deliberately separate so that
this theorem cannot be mistaken for unconditional KKT existence.

This theorem compiles as part of the real KKT necessity chain.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The diagonal objective gradient at `y`. -/
def finiteDiagonalGradient {V : Type*} (Q c y : V → ℝ) : V → ℝ :=
  fun j => Q j * y j + c j

/-- A real optimum and arbitrarily short feasible segments in each
active-cone direction yield a nonnegative multiplier for each active row.
The explicit `hshort` premise is the finite-slack argument still to be
formalized. -/
theorem finite_diagonal_kkt_of_optimal_of_short_segments
    {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R]
    (Q c y : V → ℝ) (A : R → V → ℝ) (b : R → ℝ)
    (active : Finset R)
    (hQ : ∀ j, 0 ≤ Q j)
    (hfeasible : ∀ r, b r ≤ ∑ j : V, A r j * y j)
    (htight : ∀ r ∈ active, ∑ j : V, A r j * y j = b r)
    (hoptimal : ∀ x : V → ℝ,
      (∀ r, b r ≤ ∑ j : V, A r j * x j) →
      finiteDiagonalQuadraticObjective Q c y ≤
        finiteDiagonalQuadraticObjective Q c x)
    (hshort : ∀ d : V → ℝ,
      (∀ r ∈ active, 0 ≤ ∑ j : V, A r j * d j) →
      ∀ ε : ℝ, 0 < ε →
        ∃ t : ℝ, 0 < t ∧ t < ε ∧
          ∀ r, b r ≤ ∑ j : V, A r j * (y j + t * d j)) :
    ∃ μ : active → ℝ,
      (∀ r, 0 ≤ μ r) ∧
      (∀ j, finiteDiagonalGradient Q c y j =
        ∑ r : active, μ r * A r.1 j) ∧
      (∀ r : active, ∑ j : V, A r.1 j * y j = b r.1) := by
  classical
  have hcone : ∀ d : V → ℝ,
      (∀ r : active, 0 ≤ ∑ j : V, A r.1 j * d j) →
      0 ≤ ∑ j : V, finiteDiagonalGradient Q c y j * d j := by
    intro d hd
    let G : ℝ := ∑ j : V, finiteDiagonalGradient Q c y j * d j
    let C : ℝ := ∑ j : V, Q j * (d j)^2
    have hC : 0 ≤ C := by
      dsimp [C]
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (hQ j) (sq_nonneg _)
    have hexpand (t : ℝ) :
        finiteDiagonalQuadraticObjective Q c (fun j => y j + t * d j) =
          finiteDiagonalQuadraticObjective Q c y + t * G + t^2 / 2 * C := by
      unfold finiteDiagonalQuadraticObjective
      calc
        (∑ j : V, (Q j * (y j + t * d j)^2 / 2 +
          c j * (y j + t * d j))) =
            ∑ j : V, ((Q j * (y j)^2 / 2 + c j * y j) +
              t * (finiteDiagonalGradient Q c y j * d j) +
                t^2 / 2 * (Q j * (d j)^2)) := by
                  apply Finset.sum_congr rfl
                  intro j _
                  dsimp [finiteDiagonalGradient]
                  ring
        _ = (∑ j : V, (Q j * (y j)^2 / 2 + c j * y j)) +
              t * G + t^2 / 2 * C := by
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
                  rfl
    by_contra hnot
    have hG : G < 0 := lt_of_not_ge hnot
    have hden : 0 < C + 1 := by linarith
    let ε : ℝ := -2 * G / (C + 1)
    have hε : 0 < ε := by
      dsimp [ε]
      exact div_pos (by linarith) hden
    obtain ⟨t, ht, htε, htfeasible⟩ :=
      hshort d (by intro r hr; exact hd ⟨r, hr⟩) ε hε
    have hbound : t * C < -2 * G := by
      have hratio : t * (C + 1) < -2 * G :=
        (lt_div_iff₀ hden).mp htε
      nlinarith
    have hmul := mul_lt_mul_of_pos_left hbound ht
    have hmin := hoptimal (fun j => y j + t * d j) htfeasible
    rw [hexpand] at hmin
    nlinarith
  obtain ⟨μ, hμ, hstation⟩ :=
    finite_active_cone_normal
      (fun r : active => A r.1) (finiteDiagonalGradient Q c y) hcone
  exact ⟨μ, hμ, hstation, fun r => htight r.1 r.2⟩

end FairDivision.FE
