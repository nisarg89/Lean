import FairDivision.Computation.Optimization.Prefixes.PrefixPotential
import FairDivision.Computation.Optimization.Prefixes.PrefixPositive

/-!
# Splitting the manuscript's signed price-prefix potential

The finite prefix maximum may choose fewer than its capacity. Existing
`finitePrefixBest_eq_filter_pos` therefore removes every price of the wrong
sign. On each retained sign class the score is the absolute price. This is
the exact algebraic bridge to the two signed-slot flows.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A prefix maximum can retain zero entries in its candidate set without
changing its value. -/
theorem finitePrefixBest_eq_filter_nonneg {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (k : ℕ) :
    finitePrefixBest u X k =
      finitePrefixBest u (X.filter (fun x => 0 ≤ u x)) k := by
  have hfilter : X.filter (fun x => 0 < u x) =
      (X.filter (fun x => 0 ≤ u x)).filter (fun x => 0 < u x) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hpos⟩
      exact ⟨⟨hx, le_of_lt hpos⟩, hpos⟩
    · rintro ⟨⟨hx, _⟩, hpos⟩
      exact ⟨hx, hpos⟩
  rw [finitePrefixBest_eq_filter_pos u X k,
    finitePrefixBest_eq_filter_pos u (X.filter (fun x => 0 ≤ u x)) k,
    hfilter]

/-- A negative-price prefix only uses items with strictly negative prices. -/
theorem finitePrefixBest_neg_eq_filter_neg {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (k : ℕ) :
    finitePrefixBest (fun x => -u x) X k =
      finitePrefixBest (fun x => -u x) (X.filter (fun x => u x < 0)) k := by
  rw [finitePrefixBest_eq_filter_pos (fun x => -u x) X k]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => neg_pos)

/-- A finite prefix maximum only depends on scores of its candidate set. -/
theorem finitePrefixBest_congrOn {α : Type*} [DecidableEq α]
    (u v : α → ℝ) (X : Finset α) (k : ℕ)
    (huv : ∀ x ∈ X, u x = v x) :
    finitePrefixBest u X k = finitePrefixBest v X k := by
  unfold finitePrefixBest
  apply Finset.sup'_congr
  · rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro x hx
  have hsub : S ⊆ X :=
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  exact huv x (hsub hx)

/-- On nonnegative prices, magnitude and price have the same prefix. -/
theorem finitePrefixBest_abs_nonneg_eq {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (k : ℕ) :
    finitePrefixBest (fun x => |u x|)
      (X.filter (fun x => 0 ≤ u x)) k = finitePrefixBest u X k := by
  rw [finitePrefixBest_eq_filter_nonneg u X k]
  apply finitePrefixBest_congrOn
  intro x hx
  exact abs_of_nonneg (Finset.mem_filter.mp hx).2

/-- On strictly negative prices, magnitude equals negated price. -/
theorem finitePrefixBest_abs_neg_eq {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (k : ℕ) :
    finitePrefixBest (fun x => |u x|)
      (X.filter (fun x => u x < 0)) k =
      finitePrefixBest (fun x => -u x) X k := by
  rw [finitePrefixBest_neg_eq_filter_neg u X k]
  apply finitePrefixBest_congrOn
  intro x hx
  exact abs_of_neg (Finset.mem_filter.mp hx).2

/-- The signed price potential is exactly the sum of the positive- and
negative-slot magnitude prefixes. -/
theorem signedPrefixPotential_eq_sign_groups {m : ℕ}
    (p : Fin m → ℝ) (X : Finset (Fin m)) (r : ℕ) :
    signedPrefixPotential p X r =
      ∑ t ∈ Finset.range (r + 1),
        (finitePrefixBest (fun g => |p g|)
            (X.filter (fun g => 0 ≤ p g)) (t + 1) +
          finitePrefixBest (fun g => |p g|)
            (X.filter (fun g => p g < 0)) (t + 1)) := by
  unfold signedPrefixPotential
  apply Finset.sum_congr rfl
  intro t _
  rw [← finitePrefixBest_fin p X (t + 1),
    ← finitePrefixBest_fin (fun g => -p g) X (t + 1),
    finitePrefixBest_abs_nonneg_eq p X (t + 1),
    finitePrefixBest_abs_neg_eq p X (t + 1)]

end FairDivision.Optimization
