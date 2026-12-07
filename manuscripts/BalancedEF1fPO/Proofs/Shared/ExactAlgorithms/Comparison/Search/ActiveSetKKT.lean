import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.QuadraticKKT

/-!
# Active-set soundness for the FE selected dual

The witness region stores an active subset of a larger inequality system.
Its KKT multipliers certify that the stored primal point minimizes the
regularized rational objective among all feasible points. Positively
quadratic coordinates are unique, as required for query-independent
price selection.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Exact active-set KKT certificate for a fixed rational right-hand side. -/
theorem activeSetKKT_optimal {d p k : ℕ}
    (Q c : Fin d → ℚ)
    (A : Fin p → Fin d → ℚ) (b : Fin p → ℚ)
    (active : Fin k → Fin p)
    (y : Fin d → ℚ) (μ : Fin k → ℚ)
    (hQ : ∀ i, 0 ≤ Q i) (hμ : ∀ s, 0 ≤ μ s)
    (hstation : ∀ i, Q i * y i + c i =
      ∑ s : Fin k, μ s * A (active s) i)
    (hactive : ∀ s, ∑ i : Fin d, A (active s) i * y i =
      b (active s)) :
    ∀ x : Fin d → ℚ,
      (∀ r, b r ≤ ∑ i : Fin d, A r i * x i) →
      diagonalQuadraticObjective Q c y ≤
        diagonalQuadraticObjective Q c x := by
  intro x hx
  exact diagonalQuadratic_kkt_sufficient Q c
    (fun s => A (active s)) (fun s => b (active s))
    y x μ hQ hμ hstation hactive (fun s => hx (active s))

/-- A convex combination of two feasible points remains feasible for
all active rows, in the midpoint case used to prove uniqueness. -/
theorem activeSet_midpoint_feasible {d p k : ℕ}
    (A : Fin p → Fin d → ℚ) (b : Fin p → ℚ)
    (active : Fin k → Fin p) (x y : Fin d → ℚ)
    (hx : ∀ r, b r ≤ ∑ i : Fin d, A r i * x i)
    (hy : ∀ r, b r ≤ ∑ i : Fin d, A r i * y i) :
    ∀ s, b (active s) ≤
      ∑ i : Fin d, A (active s) i * ((x i + y i) / 2) := by
  intro s
  have hsum :
      (∑ i : Fin d, A (active s) i * ((x i + y i) / 2)) =
        ((∑ i : Fin d, A (active s) i * x i) +
          (∑ i : Fin d, A (active s) i * y i)) / 2 := by
    calc
      _ = ∑ i : Fin d,
          (A (active s) i * x i + A (active s) i * y i) / 2 := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = ((∑ i : Fin d, A (active s) i * x i) +
          (∑ i : Fin d, A (active s) i * y i)) / 2 := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
  rw [hsum]
  linarith [hx (active s), hy (active s)]

/-- Any two feasible minimizers agree on each strictly quadratic price or
row-potential coordinate. -/
theorem activeSetKKT_unique_positive_coordinate {d p k : ℕ}
    (Q c : Fin d → ℚ)
    (A : Fin p → Fin d → ℚ) (b : Fin p → ℚ)
    (active : Fin k → Fin p)
    (y x : Fin d → ℚ) (μ : Fin k → ℚ)
    (hQ : ∀ j, 0 ≤ Q j) (hμ : ∀ s, 0 ≤ μ s)
    (hstation : ∀ j, Q j * y j + c j =
      ∑ s : Fin k, μ s * A (active s) j)
    (hactive : ∀ s, ∑ j : Fin d, A (active s) j * y j =
      b (active s))
    (hy : ∀ r, b r ≤ ∑ j : Fin d, A r j * y j)
    (hx : ∀ r, b r ≤ ∑ j : Fin d, A r j * x j)
    (heq : diagonalQuadraticObjective Q c x =
      diagonalQuadraticObjective Q c y)
    (i : Fin d) (hQi : 0 < Q i) : x i = y i := by
  have hmidFeasible : ∀ r, b r ≤
      ∑ j : Fin d, A r j * ((x j + y j) / 2) :=
    activeSet_midpoint_feasible A b (fun r : Fin p => r) x y hx hy
  have hmid := activeSetKKT_optimal Q c A b active y μ
    hQ hμ hstation hactive
    (fun j => (x j + y j) / 2) hmidFeasible
  exact diagonalQuadratic_unique_positive_coordinate Q c x y hQ
    heq (heq.le.trans hmid) i hQi

end FairDivision.FE
